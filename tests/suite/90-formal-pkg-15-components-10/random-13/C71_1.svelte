<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C80_0 from './C80_0.svelte';
	import C80_1 from './C80_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c71 teardown'));
	const d80 = {
		get current() {
			return [C80_0, C80_1][p0[0]];
		}
	};
</script>

<d80.current p0={p0} p1={p1} p2={p2} bind:this={bound[80]} />
