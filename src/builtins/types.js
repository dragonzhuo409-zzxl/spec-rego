// L054-types: is_array, is_boolean, is_null, is_number, is_object, is_set, is_string, type_name.
// One classifier for all eight: core/value.js typeName checks null first, then boolean, string,
// RegoNumber, array, RegoObject and RegoSet, so arrays and sets are never objects and a JS
// NaN/Infinity (never a RegoNumber) is never a number. Undefined arguments never reach a
// builtin fn: the evaluator leaves the call undefined, which is OPA's propagation.

import { defineBuiltin } from '../core/registry.js';
import { typeName } from '../core/value.js';

const getRegoType = (value) => typeName(value);

const isType = (name) => ({ fn: ([value]) => getRegoType(value) === name });

defineBuiltin('is_array', isType('array'));
defineBuiltin('is_boolean', isType('boolean'));
defineBuiltin('is_null', isType('null'));
defineBuiltin('is_number', isType('number'));
defineBuiltin('is_object', isType('object'));
defineBuiltin('is_set', isType('set'));
defineBuiltin('is_string', isType('string'));
defineBuiltin('type_name', { fn: ([value]) => getRegoType(value) });
