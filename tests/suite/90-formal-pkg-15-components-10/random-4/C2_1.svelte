<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C4_0 from './C4_0.svelte';
	import C4_1 from './C4_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c2 teardown'));
	const d4 = {
		get current() {
			return [C4_0, C4_1][p0[0]];
		}
	};
</script>

<d4.current p0={p0} p1={p1} p2={p2} bind:this={bound[4]} />
<i id="7" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
