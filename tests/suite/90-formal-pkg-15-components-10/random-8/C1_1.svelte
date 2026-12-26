<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C12_0 from './C12_0.svelte';
	import C12_1 from './C12_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d12 = {
		get current() {
			return [C12_0, C12_1][p0[0]];
		}
	};
</script>

<d12.current p0={p0} p1={p1} p2={p2} bind:this={bound[12]} />
