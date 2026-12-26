<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C5_0 from './C5_0.svelte';
	import C5_1 from './C5_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c3 teardown'));
	const d5 = {
		get current() {
			return [C5_0, C5_1][p0[0]];
		}
	};
</script>

{#if p1.length}
	<i id="4" out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
<d5.current p0={p0} p1={p1} p2={p2} bind:this={bound[5]} />
