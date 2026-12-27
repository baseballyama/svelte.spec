import { log } from './log.js';
export const shape = $state({ x: 10 });
export function grow() { shape.x += shape.x; log(shape.x); }
