<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C20 from './C20.svelte';
	import C22 from './C22.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c18 teardown'));
</script>

<C20 p0={p0} p1={p1} p2={p2} bind:this={bound[20]} />
<C22 p0={p0} p1={p1} p2={p2} bind:this={bound[22]} />
