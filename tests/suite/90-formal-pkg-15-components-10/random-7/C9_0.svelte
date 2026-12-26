<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, f3, log, number, text } from './page.svelte.js';
	import C13_0 from './C13_0.svelte';
	import C13_1 from './C13_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c9 teardown'));
	const d13 = {
		get current() {
			return [C13_0, C13_1][p0[0]];
		}
	};
</script>

<i id="10" out:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="11" out:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	<i id="12" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
</i>
<d13.current p0={p0} p1={p1} p2={p2} bind:this={bound[13]} />
