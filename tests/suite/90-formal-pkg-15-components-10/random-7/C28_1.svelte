<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f3, log, number, text } from './page.svelte.js';
	import C35_0 from './C35_0.svelte';
	import C35_1 from './C35_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c28 teardown'));
	const d35 = {
		get current() {
			return [C35_0, C35_1][p0[0]];
		}
	};
</script>

<d35.current p0={p0} p1={p1} p2={p2} bind:this={bound[35]} />
<i id="38" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="39" out:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
</i>
