import Root from './Root.svelte';
import renderer from './n.js';
import { answer, start, step, check } from './record.js';

export const mount = (flushSync) => step(flushSync, () => start(Root, renderer));
export { answer, check };
