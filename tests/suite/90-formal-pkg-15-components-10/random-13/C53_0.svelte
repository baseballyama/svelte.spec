<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f0, f1, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c53 teardown'));
</script>

<i id="54" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="55" transition:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
