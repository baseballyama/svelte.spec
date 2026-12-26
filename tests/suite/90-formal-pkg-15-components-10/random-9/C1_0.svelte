<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C3_0 from './C3_0.svelte';
	import C3_1 from './C3_1.svelte';
	import C8 from './C8.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d3 = {
		get current() {
			return [C3_0, C3_1][p0[0]];
		}
	};
</script>

<i id="2" {@attach element}>{text(p2)}</i>
<d3.current p0={p0} p1={p1} p2={p2} bind:this={bound[3]} />
<C8 p0={p0} p1={p1} p2={p2} bind:this={bound[8]} />
