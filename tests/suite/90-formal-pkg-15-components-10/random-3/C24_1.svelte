<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, log, number, text } from './page.svelte.js';
	import C31 from './C31.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c24 teardown'));
</script>

<C31 p0={p0} p1={p1} p2={p2} bind:this={bound[31]} />
<i id="34" in:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
