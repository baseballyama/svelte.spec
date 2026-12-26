<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C22_0 from './C22_0.svelte';
	import C22_1 from './C22_1.svelte';
	import C30_0 from './C30_0.svelte';
	import C30_1 from './C30_1.svelte';
	import C37_0 from './C37_0.svelte';
	import C37_1 from './C37_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c21 teardown'));
	const d22 = {
		get current() {
			return [C22_0, C22_1][p0[0]];
		}
	};
	const d30 = {
		get current() {
			return [C30_0, C30_1][p0[0]];
		}
	};
	const d37 = {
		get current() {
			return [C37_0, C37_1][p0[0]];
		}
	};
</script>

<d22.current p0={p0} p1={p1} p2={p2} bind:this={bound[22]} />
<d30.current p0={p0} p1={p1} p2={p2} bind:this={bound[30]} />
{#if p1.length}
	<d37.current p0={p0} p1={p1} p2={p2} bind:this={bound[37]} />
{/if}
