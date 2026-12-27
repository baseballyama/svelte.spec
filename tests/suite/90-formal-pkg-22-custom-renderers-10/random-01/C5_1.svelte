<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { action, attachment, log } from './record.js';
	import C6_1 from './C6_1.svelte';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	const act17 = action('act17');
	let s = 'S5';
	let y = '';
	$: y = ((s ?? '') + ('c' ?? ''));
	$: log('y16', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<i use:act17={w} {@attach attachment('att18', s)}><C6_1 a={b} bind:w={w}><s>{b}</s>{s}</C6_1></i>{((s ?? '') + ('c' ?? ''))}
