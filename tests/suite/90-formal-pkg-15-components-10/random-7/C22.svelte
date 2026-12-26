<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C23_0 from './C23_0.svelte';
	import C23_1 from './C23_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c22 teardown'));
	const d23 = {
		get current() {
			return [C23_0, C23_1][p0[0]];
		}
	};
</script>

<d23.current p0={p0} p1={p1} p2={p2} bind:this={bound[23]} />
{#if p1.length}
	<i id="26" out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
	<i id="27" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
{/if}
