<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C16_0 from './C16_0.svelte';
	import C16_1 from './C16_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c15 teardown'));
	const d16 = {
		get current() {
			return [C16_0, C16_1][p0[0]];
		}
	};
</script>

<d16.current p0={p0} p1={p1} p2={p2} bind:this={bound[16]} />
<i id="20" {@attach element}>{text(p2)}
	<i id="21" {@attach element}>{text(p2)}</i>
</i>
