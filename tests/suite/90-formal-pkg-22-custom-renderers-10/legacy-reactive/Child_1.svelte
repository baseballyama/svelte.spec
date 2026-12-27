<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { log } from './record.js';
	export let a = 'da';
	export let b = 'db';
	$: both = ((a ?? '') + (b ?? ''));
	let both = '';
	$: log('child', both);
	onMount(() => {
		log('child mount');
		return () => log('child unmount');
	});
	export function unused() {
		b = '';
	}
</script>
<x-side><b slot={a}>{both}</b></x-side>
