<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C14_0 from './C14_0.svelte';
	import C14_1 from './C14_1.svelte';
	import C21 from './C21.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d14 = {
		get current() {
			return [C14_0, C14_1][p0[0]];
		}
	};
</script>

<d14.current p0={p0} p1={p1} p2={p2} bind:this={bound[14]} />
<C21 p0={p0} p1={p1} p2={p2} bind:this={bound[21]} />
