<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C53 from './C53.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c46 teardown'));
</script>

<C53 p0={p0} p1={p1} p2={p2} bind:this={bound[53]} />
