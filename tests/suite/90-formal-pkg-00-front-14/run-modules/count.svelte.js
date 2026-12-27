import { log } from './log.js';
log('count');
export let count = 1;
let hidden = $state(1);
export function up(by) { count += by; hidden += by; log(hidden); }
export function read() { log(double); }
const double = $derived(hidden + hidden);
$effect.root(() => { $effect(() => { log('hidden ' + hidden); }); });
