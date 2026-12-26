<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C39 from './C39.svelte';
	import C41_0 from './C41_0.svelte';
	import C41_1 from './C41_1.svelte';
	import C48_0 from './C48_0.svelte';
	import C48_1 from './C48_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c38 teardown'));
	const d41 = {
		get current() {
			return [C41_0, C41_1][p0[0]];
		}
	};
	const d48 = {
		get current() {
			return [C48_0, C48_1][p0[0]];
		}
	};
</script>

<C39 p0={p0} p1={p1} p2={p2} bind:this={bound[39]} />
<d41.current p0={p0} p1={p1} p2={p2} bind:this={bound[41]} />
<d48.current p0={p0} p1={p1} p2={p2} bind:this={bound[48]} />
