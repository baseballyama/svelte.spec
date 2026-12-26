<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C8_0 from './C8_0.svelte';
	import C8_1 from './C8_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c2 teardown'));
	const d8 = {
		get current() {
			return [C8_0, C8_1][p0[0]];
		}
	};
</script>

<i id="7" {@attach element}>{text(p2)}</i>
<d8.current p0={p0} p1={p1} p2={p2} bind:this={bound[8]} />
