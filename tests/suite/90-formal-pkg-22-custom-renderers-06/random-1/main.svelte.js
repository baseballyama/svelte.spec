import Root from './C0.svelte';
import renderer from './a.js';
import { answer, start, step, check } from './record.js';

export const mount = (flushSync) => step(flushSync, () => start(Root, renderer));
export { answer, check };
