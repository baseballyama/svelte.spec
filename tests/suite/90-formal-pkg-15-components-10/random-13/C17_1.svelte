<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C28_0 from './C28_0.svelte';
	import C28_1 from './C28_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c17 teardown'));
	const d28 = {
		get current() {
			return [C28_0, C28_1][p0[0]];
		}
	};
</script>

<d28.current p0={p0} p1={p1} p2={p2} bind:this={bound[28]} />
