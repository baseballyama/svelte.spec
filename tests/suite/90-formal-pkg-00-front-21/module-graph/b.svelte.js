import { log } from './log.js';
import { state } from './a.svelte.js';
export default class Klass { k = $state(1); }
export const value = 'v';
const x = 'odd';
export { x as 'odd name' };
try { log(state); } catch (e) { log('b', e); }
