<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C35 from './C35.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c29 teardown'));
</script>

<C35 p0={p0} p1={p1} p2={p2} bind:this={bound[35]} />
