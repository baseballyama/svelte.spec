<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C38_0 from './C38_0.svelte';
	import C38_1 from './C38_1.svelte';
	import C41_0 from './C41_0.svelte';
	import C41_1 from './C41_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c37 teardown'));
	const d38 = {
		get current() {
			return [C38_0, C38_1][p0[0]];
		}
	};
	const d41 = {
		get current() {
			return [C41_0, C41_1][p0[0]];
		}
	};
</script>

<d38.current p0={p0} p1={p1} p2={p2} bind:this={bound[38]} />
<d41.current p0={p0} p1={p1} p2={p2} bind:this={bound[41]} />
