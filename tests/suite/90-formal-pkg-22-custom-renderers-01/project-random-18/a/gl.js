import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../lib.js';

export default makeRenderer(4);
export const renderer = createRenderer(makeRenderer(14));
