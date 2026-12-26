<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f3, log, number, text } from './page.svelte.js';
	import C33_0 from './C33_0.svelte';
	import C33_1 from './C33_1.svelte';
	import C37_0 from './C37_0.svelte';
	import C37_1 from './C37_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c32 teardown'));
	const d33 = {
		get current() {
			return [C33_0, C33_1][p0[0]];
		}
	};
	const d37 = {
		get current() {
			return [C37_0, C37_1][p0[0]];
		}
	};
</script>

{#if p1.length}
	<d33.current p0={p0} p1={p1} p2={p2} bind:this={bound[33]} />
{/if}
<i id="36" transition:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<d37.current p0={p0} p1={p1} p2={p2} bind:this={bound[37]} />
</i>
