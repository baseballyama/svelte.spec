<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number, read } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C1_2 from './C1_2.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1, C1_2][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} bind:this={bound[1]} />
