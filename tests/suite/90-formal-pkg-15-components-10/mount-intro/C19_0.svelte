<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f1, f2, log, number, text } from './page.svelte.js';

	let { p0 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c19 teardown'));
</script>

<i id="20" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
{#if p0.length}
	<i id="21" out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
{/if}
