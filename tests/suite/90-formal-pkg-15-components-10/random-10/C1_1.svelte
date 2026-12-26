<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, log, number, text } from './page.svelte.js';
	import C22_0 from './C22_0.svelte';
	import C22_1 from './C22_1.svelte';
	import C33_0 from './C33_0.svelte';
	import C33_1 from './C33_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d22 = {
		get current() {
			return [C22_0, C22_1][p0[0]];
		}
	};
	const d33 = {
		get current() {
			return [C33_0, C33_1][p0[0]];
		}
	};
</script>

<d22.current p0={p0} p1={p1} p2={p2} bind:this={bound[22]} />
{#if p1.length}
	<d33.current p0={p0} p1={p1} p2={p2} bind:this={bound[33]} />
{/if}
<i id="36" out:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
