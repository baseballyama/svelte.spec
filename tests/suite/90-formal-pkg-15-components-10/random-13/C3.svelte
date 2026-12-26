<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C4_0 from './C4_0.svelte';
	import C4_1 from './C4_1.svelte';
	import C8_0 from './C8_0.svelte';
	import C8_1 from './C8_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c3 teardown'));
	const d4 = {
		get current() {
			return [C4_0, C4_1][p0[0]];
		}
	};
	const d8 = {
		get current() {
			return [C8_0, C8_1][p0[0]];
		}
	};
</script>

<d4.current p0={p0} p1={p1} p2={p2} bind:this={bound[4]} />
<d8.current p0={p0} p1={p1} p2={p2} bind:this={bound[8]} />
