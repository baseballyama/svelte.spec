<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C49_0 from './C49_0.svelte';
	import C49_1 from './C49_1.svelte';
	import C54_0 from './C54_0.svelte';
	import C54_1 from './C54_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c47 teardown'));
	const d49 = {
		get current() {
			return [C49_0, C49_1][p0[0]];
		}
	};
	const d54 = {
		get current() {
			return [C54_0, C54_1][p0[0]];
		}
	};
</script>

<d49.current p0={p0} p1={p1} p2={p2} bind:this={bound[49]} />
<d54.current p0={p0} p1={p1} p2={p2} bind:this={bound[54]} />
