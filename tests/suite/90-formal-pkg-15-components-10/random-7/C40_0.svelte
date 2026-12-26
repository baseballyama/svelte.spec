<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C41 from './C41.svelte';
	import C44_0 from './C44_0.svelte';
	import C44_1 from './C44_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c40 teardown'));
	const d44 = {
		get current() {
			return [C44_0, C44_1][p0[0]];
		}
	};
</script>

<C41 p0={p0} p1={p1} p2={p2} bind:this={bound[41]} />
<d44.current p0={p0} p1={p1} p2={p2} bind:this={bound[44]} />
