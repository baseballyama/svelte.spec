<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C15_0 from './C15_0.svelte';
	import C15_1 from './C15_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c14 teardown'));
	const d15 = {
		get current() {
			return [C15_0, C15_1][p0[0]];
		}
	};
</script>

<d15.current p0={p0} p1={p1} p2={p2} bind:this={bound[15]} />
