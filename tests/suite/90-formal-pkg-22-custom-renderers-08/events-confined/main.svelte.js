import Root from './Outer.svelte';
import { set } from './state.svelte.js';
import { run } from './events.js';

export const test = (assert, flushSync, steps, listed) => run(assert, flushSync, Root, null, set, steps, listed);
