import Root from './Root.svelte';
import { set } from './state.svelte.js';
import { run } from './shared.js';

export const test = (assert, flushSync, steps, listed) =>
	run(assert, flushSync, Root, { host: 'dom', guests: ["a","z"], set }, steps, listed);
