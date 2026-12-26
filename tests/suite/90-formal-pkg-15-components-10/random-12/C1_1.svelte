<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, f2, log, number, text } from './page.svelte.js';
	import C28_0 from './C28_0.svelte';
	import C28_1 from './C28_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d28 = {
		get current() {
			return [C28_0, C28_1][p0[0]];
		}
	};
</script>

<i id="26" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="27" transition:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<d28.current p0={p0} p1={p1} p2={p2} bind:this={bound[28]} />
