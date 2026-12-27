<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S2';
	onDestroy(() => log('gone2 gone'));
	$: log('re3', w);
	$: log('re4', ((w ?? '') + (s ?? '')));
	onMount(() => {
		log('mount5 mount');
		return () => log('mount5 unmount');
	});
	let y = '';
	$: y = s;
	$: log('y6', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{a}{((b ?? '') + (a ?? ''))}
