<svelte:options runes={false} />
<script>
	import { log } from './record.js';
	import C3_0 from './C3_0.svelte';
	import C4_0 from './C4_0.svelte';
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
<C3_0 a={w} bind:w={() => ((w ?? '') + ('' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))}><s>{b}</s></C3_0><div title={y}><C4_0 a={w} bind:w={w}><s>{s}</s></C4_0>{((s ?? '') + ('c' ?? ''))}</div>
