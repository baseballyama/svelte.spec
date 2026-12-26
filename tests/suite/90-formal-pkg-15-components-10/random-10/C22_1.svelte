<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C26_0 from './C26_0.svelte';
	import C26_1 from './C26_1.svelte';
	import C30 from './C30.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c22 teardown'));
	const d26 = {
		get current() {
			return [C26_0, C26_1][p0[0]];
		}
	};
</script>

<d26.current p0={p0} p1={p1} p2={p2} bind:this={bound[26]} />
<C30 p0={p0} p1={p1} p2={p2} bind:this={bound[30]} />
