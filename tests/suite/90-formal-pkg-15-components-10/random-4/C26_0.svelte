<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C27_0 from './C27_0.svelte';
	import C27_1 from './C27_1.svelte';
	import C31_0 from './C31_0.svelte';
	import C31_1 from './C31_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c26 teardown'));
	const d27 = {
		get current() {
			return [C27_0, C27_1][p0[0]];
		}
	};
	const d31 = {
		get current() {
			return [C31_0, C31_1][p0[0]];
		}
	};
</script>

<d27.current p0={p0} p1={p1} p2={p2} bind:this={bound[27]} />
<d31.current p0={p0} p1={p1} p2={p2} bind:this={bound[31]} />
