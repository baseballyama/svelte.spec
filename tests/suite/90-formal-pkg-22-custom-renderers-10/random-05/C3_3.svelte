<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { action, attachment, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	const act13 = action('act13');
	let s = 'S3';
	let y = '';
	$: y = w;
	$: log('y11', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<div {@attach attachment('att12', ((w ?? '') + ('c' ?? '')))}><div title={((a ?? '') + ('c' ?? ''))} use:act13={((s ?? '') + ('c' ?? ''))}>{a}{y}</div></div><i>{s}</i>
