<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, f3, log, number, text } from './page.svelte.js';
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d2 = {
		get current() {
			return [C2_0, C2_1][p0[0]];
		}
	};
</script>

<d2.current p0={p0} p1={p1} p2={p2} bind:this={bound[2]} />
<i id="10" in:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="11" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
