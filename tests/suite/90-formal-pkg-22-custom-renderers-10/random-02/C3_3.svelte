<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S3';
	onMount(() => {
		log('mount9 mount');
		return () => log('mount9 unmount');
	});
	onDestroy(() => log('gone10 gone'));
	onMount(() => {
		log('mount11 mount');
		return () => log('mount11 unmount');
	});
	let y = '';
	$: y = ((a ?? '') + ('c' ?? ''));
	$: log('y12', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<div title={b}>{y}</div><div><slot>fallback</slot>{b}</div>
