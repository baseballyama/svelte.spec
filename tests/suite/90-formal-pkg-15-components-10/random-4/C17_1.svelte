<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C21_0 from './C21_0.svelte';
	import C21_1 from './C21_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c17 teardown'));
	const d21 = {
		get current() {
			return [C21_0, C21_1][p0[0]];
		}
	};
</script>

<d21.current p0={p0} p1={p1} p2={p2} bind:this={bound[21]} />
