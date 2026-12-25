import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../lib.js';

export const gl = 'not a renderer';
export default createRenderer(makeRenderer(3));
export const renderer = createRenderer(makeRenderer(13));
