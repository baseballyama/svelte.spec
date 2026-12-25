import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../../lib.js';

export default makeRenderer(5);
export const renderer = createRenderer(makeRenderer(15));
