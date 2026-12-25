import { createRenderer } from 'svelte/renderer';
import { makeRenderer } from '../lib.js';

export default createRenderer(makeRenderer(2));
export const renderer = createRenderer(makeRenderer(12));
