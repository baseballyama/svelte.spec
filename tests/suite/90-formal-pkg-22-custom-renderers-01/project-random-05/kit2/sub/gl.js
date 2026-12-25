import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../../lib.js';

export const gl = 'not a renderer';
export default createRenderer(makeRenderer(5));
export const renderer = makeRenderer(15);
