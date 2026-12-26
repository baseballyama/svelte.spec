<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f2, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c4 teardown'));
</script>

<i id="6" transition:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="7" {@attach element}>{text(p2)}</i>
