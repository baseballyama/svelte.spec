<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C21 from './C21.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c19 teardown'));
</script>

<C21 p0={p0} p1={p1} p2={p2} bind:this={bound[21]} />
