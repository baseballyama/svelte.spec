<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S1';
	onMount(() => {
		log('mount4 mount');
		return () => log('mount4 unmount');
	});
	onDestroy(() => log('gone5 gone'));
	let y = '';
	$: y = b;
	$: log('y6', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{b}<slot>fallback</slot>
