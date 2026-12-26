<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C55_0 from './C55_0.svelte';
	import C55_1 from './C55_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c53 teardown'));
	const d55 = {
		get current() {
			return [C55_0, C55_1][p0[0]];
		}
	};
</script>

<i id="54" {@attach element}>{text(p2)}</i>
<d55.current p0={p0} p1={p1} p2={p2} bind:this={bound[55]} />
