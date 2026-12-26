<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f2, log, number, text } from './page.svelte.js';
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

<i id="5" in:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="6" out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	<i id="7" {@attach element}>{text(p2)}</i>
</i>
<d8.current p0={p0} p1={p1} p2={p2} bind:this={bound[8]} />
