<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f1, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c13 teardown'));
</script>

<i id="15" transition:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="16" in:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
