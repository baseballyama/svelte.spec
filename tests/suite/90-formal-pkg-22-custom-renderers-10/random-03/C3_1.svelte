<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	import C4_1 from './C4_1.svelte';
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
<C4_1 a={((w ?? '') + ('c' ?? ''))} b={a} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} />{y}
