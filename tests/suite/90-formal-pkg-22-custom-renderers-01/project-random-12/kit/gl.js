import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../lib.js';

export default createRenderer(makeRenderer(1));
export const renderer = createRenderer(makeRenderer(11));
