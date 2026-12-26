<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C9_0 from './C9_0.svelte';
	import C9_1 from './C9_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c8 teardown'));
	const d9 = {
		get current() {
			return [C9_0, C9_1][p0[0]];
		}
	};
</script>

<d9.current p0={p0} p1={p1} p2={p2} bind:this={bound[9]} />
