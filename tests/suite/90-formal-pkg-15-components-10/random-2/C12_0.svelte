<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f3, log, number, text } from './page.svelte.js';
	import C14_0 from './C14_0.svelte';
	import C14_1 from './C14_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c12 teardown'));
	const d14 = {
		get current() {
			return [C14_0, C14_1][p0[0]];
		}
	};
</script>

<i id="13" transition:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<d14.current p0={p0} p1={p1} p2={p2} bind:this={bound[14]} />
