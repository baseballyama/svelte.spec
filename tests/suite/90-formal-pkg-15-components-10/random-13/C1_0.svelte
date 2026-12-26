<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f3, log, number, text } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C13_0 from './C13_0.svelte';
	import C13_1 from './C13_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d13 = {
		get current() {
			return [C13_0, C13_1][p0[0]];
		}
	};
</script>

<i id="2" in:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<C3 p0={p0} p1={p1} p2={p2} bind:this={bound[3]} />
<d13.current p0={p0} p1={p1} p2={p2} bind:this={bound[13]} />
