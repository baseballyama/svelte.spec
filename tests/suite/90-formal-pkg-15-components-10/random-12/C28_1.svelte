<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C35 from './C35.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c28 teardown'));
</script>

{#if p1.length}
	<i id="33" {@attach element}>{text(p2)}</i>
	<i id="34" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
<C35 p0={p0} p1={p1} p2={p2} bind:this={bound[35]} />
