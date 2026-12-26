<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, log, number, text } from './page.svelte.js';
	import C32_0 from './C32_0.svelte';
	import C32_1 from './C32_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c30 teardown'));
	const d32 = {
		get current() {
			return [C32_0, C32_1][p0[0]];
		}
	};
</script>

<d32.current p0={p0} p1={p1} p2={p2} bind:this={bound[32]} />
<i id="36" in:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
