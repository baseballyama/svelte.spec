<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C10 from './C10.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c3 teardown'));
</script>

<C10 p0={p0} p1={p1} p2={p2} bind:this={bound[10]} />
