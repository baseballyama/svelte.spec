<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { log } from './record.js';
	import C4_3 from './C4_3.svelte';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S3';
	let y = '';
	$: y = b;
	$: log('y8', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C4_3 a={((w ?? '') + ('c' ?? ''))} b={a} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} />{y}
