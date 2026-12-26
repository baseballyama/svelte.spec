<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C17_0 from './C17_0.svelte';
	import C17_1 from './C17_1.svelte';
	import C21_0 from './C21_0.svelte';
	import C21_1 from './C21_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c16 teardown'));
	const d17 = {
		get current() {
			return [C17_0, C17_1][p0[0]];
		}
	};
	const d21 = {
		get current() {
			return [C21_0, C21_1][p0[0]];
		}
	};
</script>

<d17.current p0={p0} p1={p1} p2={p2} bind:this={bound[17]} />
<d21.current p0={p0} p1={p1} p2={p2} bind:this={bound[21]} />
