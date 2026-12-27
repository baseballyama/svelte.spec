<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { action, attachment, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	const act21 = action('act21');
	let s = 'S6';
	let y = '';
	$: y = b;
	$: log('y19', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<div title={((s ?? '') + ('c' ?? ''))} {@attach attachment('att20', a)}><slot>fallback</slot></div><i title={y} use:act21={a}>{((s ?? '') + ('c' ?? ''))}</i>
