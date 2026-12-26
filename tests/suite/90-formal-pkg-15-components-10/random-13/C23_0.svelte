<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f0, f2, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c23 teardown'));
</script>

<i id="24" in:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="25" transition:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
