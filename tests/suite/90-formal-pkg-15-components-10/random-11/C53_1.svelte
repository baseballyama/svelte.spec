<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, log, number, text } from './page.svelte.js';
	import C59_0 from './C59_0.svelte';
	import C59_1 from './C59_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c53 teardown'));
	const d59 = {
		get current() {
			return [C59_0, C59_1][p0[0]];
		}
	};
</script>

{#if p1.length}
	<i id="58" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
<d59.current p0={p0} p1={p1} p2={p2} bind:this={bound[59]} />
