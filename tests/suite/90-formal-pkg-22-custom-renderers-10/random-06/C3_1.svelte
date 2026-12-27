<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { attachment, log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	export let w = 'dw';
	let s = 'S3';
	onMount(() => {
		log('mount7 mount');
		return () => log('mount7 unmount');
	});
	let y = '';
	$: y = a;
	$: log('y8', y);
	export function change() {
		s = ((s ?? '') + ('+' ?? ''));
	}
	export function send() {
		w = ((w ?? '') + ('*' ?? ''));
	}
</script>
<b title={y} {@attach attachment('att9', ((b ?? '') + (a ?? '')))}>{a}</b><slot>fallback</slot>
