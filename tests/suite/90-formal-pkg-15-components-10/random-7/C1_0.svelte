<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, f3, log, number, text } from './page.svelte.js';
	import C5 from './C5.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
</script>

<i id="2" out:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<i id="3" transition:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="4" transition:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
</i>
<C5 p0={p0} p1={p1} p2={p2} bind:this={bound[5]} />
