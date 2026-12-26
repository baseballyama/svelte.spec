<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C24_0 from './C24_0.svelte';
	import C24_1 from './C24_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c23 teardown'));
	const d24 = {
		get current() {
			return [C24_0, C24_1][p0[0]];
		}
	};
</script>

<d24.current p0={p0} p1={p1} p2={p2} bind:this={bound[24]} />
