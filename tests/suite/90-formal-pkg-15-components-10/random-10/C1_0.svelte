<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, f3, log, number, text } from './page.svelte.js';
	import C5_0 from './C5_0.svelte';
	import C5_1 from './C5_1.svelte';
	import C15 from './C15.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d5 = {
		get current() {
			return [C5_0, C5_1][p0[0]];
		}
	};
</script>

<i id="2" in:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="3" transition:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	<i id="4" in:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
</i>
<d5.current p0={p0} p1={p1} p2={p2} bind:this={bound[5]} />
<C15 p0={p0} p1={p1} p2={p2} bind:this={bound[15]} />
