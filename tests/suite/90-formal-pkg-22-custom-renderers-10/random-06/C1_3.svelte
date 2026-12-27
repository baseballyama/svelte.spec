<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { attachment, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S1';
	log('log0', w);
	$: log('re1', w);
	let y = '';
	$: y = s;
	$: log('y2', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{((b ?? '') + (a ?? ''))}<i {@attach attachment('att3', ((w ?? '') + ('c' ?? '')))}><slot>fallback</slot><slot>fallback</slot></i>
