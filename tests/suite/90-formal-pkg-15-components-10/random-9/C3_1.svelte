<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f3, log, number, text } from './page.svelte.js';
	import C6 from './C6.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c3 teardown'));
</script>

<i id="5" transition:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<C6 p0={p0} p1={p1} p2={p2} bind:this={bound[6]} />
