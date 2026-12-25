import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../lib.js';

export const gl = 'not a renderer';
export default makeRenderer(1);
export const renderer = createRenderer(makeRenderer(11));
