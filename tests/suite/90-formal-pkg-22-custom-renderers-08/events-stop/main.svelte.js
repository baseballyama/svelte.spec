import Root from './Scene.svelte';
import { set } from './state.svelte.js';
import { run } from './events.js';
import renderer from './a.js';

export const test = (assert, flushSync, steps, listed) => run(assert, flushSync, Root, renderer, set, steps, listed);
