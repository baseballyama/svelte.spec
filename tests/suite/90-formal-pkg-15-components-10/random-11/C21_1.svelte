<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, log, number, text } from './page.svelte.js';
	import C41_0 from './C41_0.svelte';
	import C41_1 from './C41_1.svelte';
	import C48 from './C48.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c21 teardown'));
	const d41 = {
		get current() {
			return [C41_0, C41_1][p0[0]];
		}
	};
</script>

<d41.current p0={p0} p1={p1} p2={p2} bind:this={bound[41]} />
{#if p1.length}
	<C48 p0={p0} p1={p1} p2={p2} bind:this={bound[48]} />
	{#if p1.length}
		<i id="50" {@attach element}>{text(p2)}</i>
		<i id="51" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	{/if}
{/if}
