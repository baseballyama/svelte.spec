<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { attachment, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S5';
	$: log('re14', b);
	let y = '';
	$: y = a;
	$: log('y15', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{y}{#if w}<b><div title={b} {@attach attachment('att16', w)}></div>{w}</b>{a}{/if}
