let d = $derived(1);
let s = $state(1);
s = 2;
export { a as d } from './other.js';
export * as s from './other.js';
export * from './other.js';
