<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';

	let { p0, p1 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c7 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][p0[0]];
		}
	};
</script>

<d1.current p0={p1} bind:this={bound[1]} />
