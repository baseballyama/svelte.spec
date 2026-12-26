import Root from './Root.svelte';
import renderer from './a.js';
import { state } from './state.svelte.js';
import { answer, start, step, check } from './record.js';

export const mount = (flushSync) => step(flushSync, () => start(Root, renderer));
export const show = (flushSync, id) => step(flushSync, () => (state[id] = true));
export { answer, check };
