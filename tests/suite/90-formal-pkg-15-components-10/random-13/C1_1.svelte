<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f2, f3, log, number, text } from './page.svelte.js';
	import C17_0 from './C17_0.svelte';
	import C17_1 from './C17_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d17 = {
		get current() {
			return [C17_0, C17_1][p0[0]];
		}
	};
</script>

<d17.current p0={p0} p1={p1} p2={p2} bind:this={bound[17]} />
<i id="33" in:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	{#if p1.length}
		<i id="34" in:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	{/if}
	{#if p1.length}
		<i id="35" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
		<i id="36" in:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	{/if}
</i>
