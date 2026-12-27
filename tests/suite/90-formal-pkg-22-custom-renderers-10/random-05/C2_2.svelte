<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	import C3_2 from './C3_2.svelte';
	import C4_2 from './C4_2.svelte';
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
<C3_2 a={w} bind:w={() => ((w ?? '') + ('' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))}><s>{b}</s></C3_2><div title={y}><C4_2 a={w} bind:w={w}><s>{s}</s></C4_2>{((s ?? '') + ('c' ?? ''))}</div>
