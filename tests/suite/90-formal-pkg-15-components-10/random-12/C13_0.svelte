<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C14_0 from './C14_0.svelte';
	import C14_1 from './C14_1.svelte';
	import C19_0 from './C19_0.svelte';
	import C19_1 from './C19_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c13 teardown'));
	const d14 = {
		get current() {
			return [C14_0, C14_1][p0[0]];
		}
	};
	const d19 = {
		get current() {
			return [C19_0, C19_1][p0[0]];
		}
	};
</script>

<d14.current p0={p0} p1={p1} p2={p2} bind:this={bound[14]} />
<d19.current p0={p0} p1={p1} p2={p2} bind:this={bound[19]} />
