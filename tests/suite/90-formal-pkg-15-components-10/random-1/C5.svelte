<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C6_0 from './C6_0.svelte';
	import C6_1 from './C6_1.svelte';
	import C10_0 from './C10_0.svelte';
	import C10_1 from './C10_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c5 teardown'));
	const d6 = {
		get current() {
			return [C6_0, C6_1][p0[0]];
		}
	};
	const d10 = {
		get current() {
			return [C10_0, C10_1][p0[0]];
		}
	};
</script>

<d6.current p0={p0} p1={p1} p2={p2} bind:this={bound[6]} />
<d10.current p0={p0} p1={p1} p2={p2} bind:this={bound[10]} />
