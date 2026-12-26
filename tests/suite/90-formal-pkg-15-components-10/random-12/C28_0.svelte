<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C29 from './C29.svelte';
	import C31 from './C31.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c28 teardown'));
</script>

<C29 p0={p0} p1={p1} p2={p2} bind:this={bound[29]} />
<C31 p0={p0} p1={p1} p2={p2} bind:this={bound[31]} />
