<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f3, log, number, read, text } from './page.svelte.js';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
</script>

<i id="1" out:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
{#if read(1).length}
	<i id="2" out:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
{/if}
