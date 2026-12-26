<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C25_0 from './C25_0.svelte';
	import C25_1 from './C25_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c24 teardown'));
	const d25 = {
		get current() {
			return [C25_0, C25_1][p0[0]];
		}
	};
</script>

<d25.current p0={p0} p1={p1} p2={p2} bind:this={bound[25]} />
