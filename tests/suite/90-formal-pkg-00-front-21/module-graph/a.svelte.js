import { log } from './log.js';
import { value } from './b.svelte.js';
export const state = $state({ n: 1 });
export let plain = 'p';
export default function () { return 'made ' + value + state.n; }
export function bump() { state.n++; plain += '+'; }
export { bump as self };
log('a');
