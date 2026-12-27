<svelte:options runes={false} customRenderer="./z.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S3';
	$: log('re10', w);
	$: log('re11', w);
	onMount(() => {
		log('mount12 mount');
		return () => log('mount12 unmount');
	});
	let y = '';
	$: y = ((w ?? '') + (s ?? ''));
	$: log('y13', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
{y}{w}
