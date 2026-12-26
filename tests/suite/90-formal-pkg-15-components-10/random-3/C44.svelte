<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C45_0 from './C45_0.svelte';
	import C45_1 from './C45_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c44 teardown'));
	const d45 = {
		get current() {
			return [C45_0, C45_1][p0[0]];
		}
	};
</script>

<d45.current p0={p0} p1={p1} p2={p2} bind:this={bound[45]} />
