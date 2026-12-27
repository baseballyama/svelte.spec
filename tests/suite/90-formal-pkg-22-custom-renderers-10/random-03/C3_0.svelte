<svelte:options runes={false} />
<script>
	import { log } from './record.js';
	import C4_0 from './C4_0.svelte';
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
<C4_0 a={((w ?? '') + ('c' ?? ''))} b={a} bind:w={() => ((w ?? '') + ('<' ?? '')), (v) => (w = ((v ?? '') + ('~' ?? '')))} />{y}
