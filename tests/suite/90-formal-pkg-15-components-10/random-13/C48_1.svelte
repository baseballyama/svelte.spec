<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, log, number } from './page.svelte.js';
	import C53_0 from './C53_0.svelte';
	import C53_1 from './C53_1.svelte';
	import C58 from './C58.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c48 teardown'));
	const d53 = {
		get current() {
			return [C53_0, C53_1][p0[0]];
		}
	};
</script>

<d53.current p0={p0} p1={p1} p2={p2} bind:this={bound[53]} />
<C58 p0={p0} p1={p1} p2={p2} bind:this={bound[58]} />
