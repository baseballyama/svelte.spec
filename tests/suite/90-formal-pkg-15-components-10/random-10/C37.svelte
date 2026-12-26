<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, f2, log, number, text } from './page.svelte.js';
	import C41_0 from './C41_0.svelte';
	import C41_1 from './C41_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c37 teardown'));
	const d41 = {
		get current() {
			return [C41_0, C41_1][p0[0]];
		}
	};
</script>

<i id="38" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="39" in:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	<i id="40" out:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
</i>
<d41.current p0={p0} p1={p1} p2={p2} bind:this={bound[41]} />
