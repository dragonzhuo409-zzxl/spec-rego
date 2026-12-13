// L023-in: Membership: `x in xs` and `k, v in xs` over arrays, objects, sets and other values. Its row is in
// DESIGN.md "Leaves". The seed's stub: everything it registers throws this leaf's not-implemented RegoError; the
// leaf's pull request replaces it whole.

import { notImplemented } from '../core/errors.js';
import { defineSpecial, defineSyntax } from '../core/registry.js';

const LEAF = 'L023-in';
const stub = () => notImplemented(LEAF);

defineSyntax('infix', 'in', stub);
defineSpecial('internal.member_2', stub);
defineSpecial('internal.member_3', stub);
