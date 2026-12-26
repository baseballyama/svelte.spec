<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f2, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C17_0 from './C17_0.svelte';
	import C17_1 from './C17_1.svelte';
	import C26_0 from './C26_0.svelte';
	import C26_1 from './C26_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d17 = {
		get current() {
			return [C17_0, C17_1][read(0)[0]];
		}
	};
	const d26 = {
		get current() {
			return [C26_0, C26_1][read(1)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
{#if read(3).length}
	{#if read(3).length}
		<i id="12" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(6))}</i>
		<i id="13" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}</i>
	{/if}
	<i id="14" in:f2|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(6))}</i>
	<i id="15" {@attach element}>{text(read(5))}</i>
{/if}
<i id="16" {@attach element}>{text(read(6))}</i>
{#if read(4).length}
	<d17.current p0={read(1)} p1={read(3)} p2={read(6)} bind:this={bound[17]} />
	<d26.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[26]} />
{/if}
