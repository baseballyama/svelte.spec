<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f0, f1, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c37 teardown'));
</script>

<i id="38" transition:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="39" transition:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
