<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C63_0 from './C63_0.svelte';
	import C63_1 from './C63_1.svelte';
	import C68 from './C68.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c61 teardown'));
	const d63 = {
		get current() {
			return [C63_0, C63_1][p0[0]];
		}
	};
</script>

<d63.current p0={p0} p1={p1} p2={p2} bind:this={bound[63]} />
<C68 p0={p0} p1={p1} p2={p2} bind:this={bound[68]} />
