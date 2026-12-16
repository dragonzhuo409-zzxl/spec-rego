// Function replacements are scoped to a single literal.

import { intercept } from '../core/eval.js';
import { defineHook } from '../core/registry.js';
import { addFunctionOverride, interceptCall, interceptExpr } from './with-functions/calls.js';
import { interceptWith } from './with-functions/literal.js';

defineHook('with-function', addFunctionOverride);
intercept('literal', 'With', interceptWith);
intercept('node', 'Call', interceptCall);
intercept('literal', 'Expr', interceptExpr);
