<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C40_0 from './C40_0.svelte';
	import C40_1 from './C40_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c20 teardown'));
	const d40 = {
		get current() {
			return [C40_0, C40_1][p0[0]];
		}
	};
</script>

<d40.current p0={p0} p1={p1} p2={p2} bind:this={bound[40]} />
<i id="50" {@attach element}>{text(p2)}</i>
<i id="51" {@attach element}>{text(p2)}</i>
