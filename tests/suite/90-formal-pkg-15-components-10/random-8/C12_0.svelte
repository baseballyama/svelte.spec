<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f1, f3, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c12 teardown'));
</script>

{#if p1.length}
	<i id="13" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	<i id="14" transition:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
