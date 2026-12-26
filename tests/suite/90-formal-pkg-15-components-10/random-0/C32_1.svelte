<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f1, log, number, text } from './page.svelte.js';
	import C40 from './C40.svelte';
	import C50 from './C50.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c32 teardown'));
</script>

<C40 p0={p0} p1={p1} p2={p2} bind:this={bound[40]} />
<i id="47" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
	<i id="48" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}
		<i id="49" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	</i>
	<C50 p0={p0} p1={p1} p2={p2} bind:this={bound[50]} />
</i>
