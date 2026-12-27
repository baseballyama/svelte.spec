<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	import C3_1 from './C3_1.svelte';
	import C4_1 from './C4_1.svelte';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S2';
	$: log('re9', s);
	let y = '';
	$: y = w;
	$: log('y10', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C3_1 a={w} bind:w={() => ((w ?? '') + ('' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))}><s>{b}</s></C3_1><div title={y}><C4_1 a={w} bind:w={w}><s>{s}</s></C4_1>{((s ?? '') + ('c' ?? ''))}</div>
