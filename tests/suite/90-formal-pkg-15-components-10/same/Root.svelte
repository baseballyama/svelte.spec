<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number, read } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(2)} bind:this={bound[1]} />
