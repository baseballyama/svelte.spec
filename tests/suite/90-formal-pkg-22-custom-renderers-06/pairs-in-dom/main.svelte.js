import Root from './Root.svelte';
import { answer, start, step, check } from './record.js';

export const mount = (flushSync) => step(flushSync, () => start(Root, null));
export { answer, check };
