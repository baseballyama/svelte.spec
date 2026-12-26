<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C42_0 from './C42_0.svelte';
	import C42_1 from './C42_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c32 teardown'));
	const d42 = {
		get current() {
			return [C42_0, C42_1][p0[0]];
		}
	};
</script>

<d42.current p0={p0} p1={p1} p2={p2} bind:this={bound[42]} />
