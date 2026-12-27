<svelte:options runes={false} />
<script>
	import { action, attachment, log } from './record.js';
	import C6_0 from './C6_0.svelte';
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
<i use:act17={w} {@attach attachment('att18', s)}><C6_0 a={b} bind:w={w}><s>{b}</s>{s}</C6_0></i>{((s ?? '') + ('c' ?? ''))}
