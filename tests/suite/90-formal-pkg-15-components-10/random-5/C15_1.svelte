<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C18 from './C18.svelte';
	import C23 from './C23.svelte';
	import C29_0 from './C29_0.svelte';
	import C29_1 from './C29_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c15 teardown'));
	const d29 = {
		get current() {
			return [C29_0, C29_1][p0[0]];
		}
	};
</script>

<C18 p0={p0} p1={p1} p2={p2} bind:this={bound[18]} />
<C23 p0={p0} p1={p1} p2={p2} bind:this={bound[23]} />
<d29.current p0={p0} p1={p1} p2={p2} bind:this={bound[29]} />
