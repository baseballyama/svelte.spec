<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f3, log, number, text } from './page.svelte.js';
	import C40_0 from './C40_0.svelte';
	import C40_1 from './C40_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c39 teardown'));
	const d40 = {
		get current() {
			return [C40_0, C40_1][p0[0]];
		}
	};
</script>

<d40.current p0={p0} p1={p1} p2={p2} bind:this={bound[40]} />
{#if p1.length}
	<i id="47" out:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
