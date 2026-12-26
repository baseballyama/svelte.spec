<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f1, f3, log, number, text } from './page.svelte.js';
	import C4_0 from './C4_0.svelte';
	import C4_1 from './C4_1.svelte';
	import C8 from './C8.svelte';
	import C12_0 from './C12_0.svelte';
	import C12_1 from './C12_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d4 = {
		get current() {
			return [C4_0, C4_1][p0[0]];
		}
	};
	const d12 = {
		get current() {
			return [C12_0, C12_1][p0[0]];
		}
	};
</script>

<i id="2" transition:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="3" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<d4.current p0={p0} p1={p1} p2={p2} bind:this={bound[4]} />
	<C8 p0={p0} p1={p1} p2={p2} bind:this={bound[8]} />
</i>
<i id="11" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<d12.current p0={p0} p1={p1} p2={p2} bind:this={bound[12]} />
	{#if p1.length}
		<i id="17" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
		<i id="18" out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	{/if}
</i>
