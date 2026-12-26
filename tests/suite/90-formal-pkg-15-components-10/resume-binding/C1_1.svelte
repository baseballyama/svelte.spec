<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C4 from './C4.svelte';

	let { p0 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
</script>

<i id="3" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
<C4 p0={p0} bind:this={bound[4]} />
