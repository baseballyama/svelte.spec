<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C20_0 from './C20_0.svelte';
	import C20_1 from './C20_1.svelte';
	import C23_0 from './C23_0.svelte';
	import C23_1 from './C23_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c15 teardown'));
	const d20 = {
		get current() {
			return [C20_0, C20_1][p0[0]];
		}
	};
	const d23 = {
		get current() {
			return [C23_0, C23_1][p0[0]];
		}
	};
</script>

<d20.current p0={p0} p1={p1} p2={p2} bind:this={bound[20]} />
<d23.current p0={p0} p1={p1} p2={p2} bind:this={bound[23]} />
