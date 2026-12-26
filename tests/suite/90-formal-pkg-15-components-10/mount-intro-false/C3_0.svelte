<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f0, f2, log, number, read, text } from './page.svelte.js';

	let { p0 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c3 teardown'));
</script>

<i id="4" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
{#if read(1).length}
	<i id="5" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
{/if}
