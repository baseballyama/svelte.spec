<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { action, log } from './record.js';
	import C6_1 from './C6_1.svelte';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	const act22 = action('act22');
	let s = 'S5';
	log('log16', s);
	$: log('re17', ((s ?? '') + (a ?? '')));
	let y = '';
	$: y = ((a ?? '') + (b ?? ''));
	$: log('y18', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<C6_1 a={a} b={((a ?? '') + (w ?? ''))} bind:w={w} /><i use:act22={b}>{((a ?? '') + (a ?? ''))}{s}</i>
