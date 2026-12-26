<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C18_0 from './C18_0.svelte';
	import C18_1 from './C18_1.svelte';
	import C23_0 from './C23_0.svelte';
	import C23_1 from './C23_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c17 teardown'));
	const d18 = {
		get current() {
			return [C18_0, C18_1][p0[0]];
		}
	};
	const d23 = {
		get current() {
			return [C23_0, C23_1][p0[0]];
		}
	};
</script>

<d18.current p0={p0} p1={p1} p2={p2} bind:this={bound[18]} />
<d23.current p0={p0} p1={p1} p2={p2} bind:this={bound[23]} />
