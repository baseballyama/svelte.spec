<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	const act19 = action('act19');
	let s = 'S4';
	$: log('re14', ((s ?? '') + (w ?? '')));
	onMount(() => {
		log('mount15 mount');
		return () => log('mount15 unmount');
	});
	onMount(() => {
		log('mount16 mount');
		return () => log('mount16 unmount');
	});
	$: log('re17', b);
	let y = '';
	$: y = a;
	$: log('y18', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<b><div use:act19={a}>{b}<div title={b} {@attach attachment('att20', ((s ?? '') + (b ?? '')))}></div></div>{b}</b><div title={y}>{s}<div>{a}<slot>fallback</slot></div></div>
