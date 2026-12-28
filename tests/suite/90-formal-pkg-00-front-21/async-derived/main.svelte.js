import { log } from './log.js';
let n = $state(2);
export async function f() { const d = $derived((log('compute'), await n)); log(d); }
export const root = () => { $effect.root(() => { f().catch((e) => log('caught', e)); }); };
