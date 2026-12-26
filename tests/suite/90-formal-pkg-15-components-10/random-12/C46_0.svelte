<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C47 from './C47.svelte';
	import C49_0 from './C49_0.svelte';
	import C49_1 from './C49_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c46 teardown'));
	const d49 = {
		get current() {
			return [C49_0, C49_1][p0[0]];
		}
	};
</script>

<C47 p0={p0} p1={p1} p2={p2} bind:this={bound[47]} />
<d49.current p0={p0} p1={p1} p2={p2} bind:this={bound[49]} />
