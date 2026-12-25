import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../../lib.js';

export default createRenderer(makeRenderer(6));
export const renderer = makeRenderer(16);
