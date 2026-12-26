<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f2, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c14 teardown'));
</script>

{#if p1.length}
	<i id="19" out:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
<i id="20" {@attach element}>{text(p2)}</i>
