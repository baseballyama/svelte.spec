<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, f2, log, number, text } from './page.svelte.js';
	import C31_0 from './C31_0.svelte';
	import C31_1 from './C31_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c28 teardown'));
	const d31 = {
		get current() {
			return [C31_0, C31_1][p0[0]];
		}
	};
</script>

{#if p1.length}
	<i id="29" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	<i id="30" transition:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
<d31.current p0={p0} p1={p1} p2={p2} bind:this={bound[31]} />
