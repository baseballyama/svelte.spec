<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C6_0 from './C6_0.svelte';
	import C6_1 from './C6_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c3 teardown'));
	const d6 = {
		get current() {
			return [C6_0, C6_1][p0[0]];
		}
	};
</script>

<i id="4" in:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="5" {@attach element}>{text(p2)}</i>
</i>
<d6.current p0={p0} p1={p1} p2={p2} bind:this={bound[6]} />
