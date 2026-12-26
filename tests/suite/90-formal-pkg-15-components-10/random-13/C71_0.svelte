<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C72_0 from './C72_0.svelte';
	import C72_1 from './C72_1.svelte';
	import C75_0 from './C75_0.svelte';
	import C75_1 from './C75_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c71 teardown'));
	const d72 = {
		get current() {
			return [C72_0, C72_1][p0[0]];
		}
	};
	const d75 = {
		get current() {
			return [C75_0, C75_1][p0[0]];
		}
	};
</script>

<d72.current p0={p0} p1={p1} p2={p2} bind:this={bound[72]} />
<d75.current p0={p0} p1={p1} p2={p2} bind:this={bound[75]} />
