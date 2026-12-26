<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C48 from './C48.svelte';
	import C50_0 from './C50_0.svelte';
	import C50_1 from './C50_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c47 teardown'));
	const d50 = {
		get current() {
			return [C50_0, C50_1][p0[0]];
		}
	};
</script>

<C48 p0={p0} p1={p1} p2={p2} bind:this={bound[48]} />
<d50.current p0={p0} p1={p1} p2={p2} bind:this={bound[50]} />
