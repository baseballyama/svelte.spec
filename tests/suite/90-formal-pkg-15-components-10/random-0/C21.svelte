<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, log, number, text } from './page.svelte.js';
	import C22_0 from './C22_0.svelte';
	import C22_1 from './C22_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c21 teardown'));
	const d22 = {
		get current() {
			return [C22_0, C22_1][p0[0]];
		}
	};
</script>

<d22.current p0={p0} p1={p1} p2={p2} bind:this={bound[22]} />
<i id="26" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="27" {@attach element}>{text(p2)}</i>
</i>
