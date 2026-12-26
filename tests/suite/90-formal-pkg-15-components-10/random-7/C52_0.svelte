<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C53 from './C53.svelte';
	import C56_0 from './C56_0.svelte';
	import C56_1 from './C56_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c52 teardown'));
	const d56 = {
		get current() {
			return [C56_0, C56_1][p0[0]];
		}
	};
</script>

<C53 p0={p0} p1={p1} p2={p2} bind:this={bound[53]} />
<d56.current p0={p0} p1={p1} p2={p2} bind:this={bound[56]} />
