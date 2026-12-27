import { read } from './read.js';

let s = $state(1);
s = 2;

export * as s from './other.js';
export const value = read(() => s);
