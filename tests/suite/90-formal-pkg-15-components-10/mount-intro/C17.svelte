<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, event, f1, log, number, text } from './page.svelte.js';

	let { p0 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c17 teardown'));
</script>

<i id="18" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
