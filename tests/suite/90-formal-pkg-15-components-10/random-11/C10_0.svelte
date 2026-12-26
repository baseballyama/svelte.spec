<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C11_0 from './C11_0.svelte';
	import C11_1 from './C11_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c10 teardown'));
	const d11 = {
		get current() {
			return [C11_0, C11_1][p0[0]];
		}
	};
</script>

<d11.current p0={p0} p1={p1} p2={p2} bind:this={bound[11]} />
