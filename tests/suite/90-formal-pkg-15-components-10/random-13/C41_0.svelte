<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C42 from './C42.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c41 teardown'));
</script>

<C42 p0={p0} p1={p1} p2={p2} bind:this={bound[42]} />
