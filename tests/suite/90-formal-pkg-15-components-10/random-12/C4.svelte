<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f3, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c4 teardown'));
</script>

<i id="5" {@attach element}>{text(p2)}</i>
<i id="6" transition:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
