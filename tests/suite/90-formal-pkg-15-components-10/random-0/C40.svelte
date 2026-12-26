<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C42_0 from './C42_0.svelte';
	import C42_1 from './C42_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c40 teardown'));
	const d42 = {
		get current() {
			return [C42_0, C42_1][p0[0]];
		}
	};
</script>

<i id="41" {@attach element}>{text(p2)}</i>
<d42.current p0={p0} p1={p1} p2={p2} bind:this={bound[42]} />
