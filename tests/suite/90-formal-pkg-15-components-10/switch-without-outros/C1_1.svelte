<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f3, log, number, text } from './page.svelte.js';

	let { p0 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
</script>

<i id="4" out:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
