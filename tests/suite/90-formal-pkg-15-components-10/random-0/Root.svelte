<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number, read } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C28_0 from './C28_0.svelte';
	import C28_1 from './C28_1.svelte';
	import C32_0 from './C32_0.svelte';
	import C32_1 from './C32_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d28 = {
		get current() {
			return [C28_0, C28_1][read(0)[0]];
		}
	};
	const d32 = {
		get current() {
			return [C32_0, C32_1][read(1)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
<d28.current p0={read(1)} p1={read(4)} p2={read(5)} bind:this={bound[28]} />
<d32.current p0={read(2)} p1={read(3)} p2={read(5)} bind:this={bound[32]} />
