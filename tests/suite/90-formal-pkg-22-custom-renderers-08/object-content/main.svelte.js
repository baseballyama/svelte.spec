import Root from './Root.svelte';
import { set } from './state.svelte.js';
import { run } from './object.js';

export const test = (assert, flushSync, steps, listed) => run(assert, flushSync, Root, set, steps, listed);
