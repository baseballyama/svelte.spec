<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C20_0 from './C20_0.svelte';
	import C20_1 from './C20_1.svelte';
	import C24_0 from './C24_0.svelte';
	import C24_1 from './C24_1.svelte';
	import C35_0 from './C35_0.svelte';
	import C35_1 from './C35_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d20 = {
		get current() {
			return [C20_0, C20_1][p0[0]];
		}
	};
	const d24 = {
		get current() {
			return [C24_0, C24_1][p0[0]];
		}
	};
	const d35 = {
		get current() {
			return [C35_0, C35_1][p0[0]];
		}
	};
</script>

<d20.current p0={p0} p1={p1} p2={p2} bind:this={bound[20]} />
<d24.current p0={p0} p1={p1} p2={p2} bind:this={bound[24]} />
<d35.current p0={p0} p1={p1} p2={p2} bind:this={bound[35]} />
