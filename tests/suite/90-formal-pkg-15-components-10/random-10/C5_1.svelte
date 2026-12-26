<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C10_0 from './C10_0.svelte';
	import C10_1 from './C10_1.svelte';
	import C13 from './C13.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c5 teardown'));
	const d10 = {
		get current() {
			return [C10_0, C10_1][p0[0]];
		}
	};
</script>

<d10.current p0={p0} p1={p1} p2={p2} bind:this={bound[10]} />
<C13 p0={p0} p1={p1} p2={p2} bind:this={bound[13]} />
