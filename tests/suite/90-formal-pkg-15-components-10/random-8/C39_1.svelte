<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f1, f3, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c39 teardown'));
</script>

<i id="48" transition:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="49" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
