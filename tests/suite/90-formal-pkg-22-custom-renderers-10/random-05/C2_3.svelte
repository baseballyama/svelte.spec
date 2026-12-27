<svelte:options runes={false} />
<script>
	import { log } from './record.js';
	import C3_3 from './C3_3.svelte';
	import C4_3 from './C4_3.svelte';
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
<C3_3 a={w} bind:w={() => ((w ?? '') + ('' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))}><s>{b}</s></C3_3><div title={y}><C4_3 a={w} bind:w={w}><s>{s}</s></C4_3>{((s ?? '') + ('c' ?? ''))}</div>
