<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';
	import C13_0 from './C13_0.svelte';
	import C13_1 from './C13_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d2 = {
		get current() {
			return [C2_0, C2_1][p0[0]];
		}
	};
	const d13 = {
		get current() {
			return [C13_0, C13_1][p0[0]];
		}
	};
</script>

<d2.current p0={p0} p1={p1} p2={p2} bind:this={bound[2]} />
<d13.current p0={p0} p1={p1} p2={p2} bind:this={bound[13]} />
