<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f3, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C37 from './C37.svelte';
	import C46_0 from './C46_0.svelte';
	import C46_1 from './C46_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d46 = {
		get current() {
			return [C46_0, C46_1][read(1)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
{#if read(4).length}
	<C37 p0={read(2)} p1={read(4)} p2={read(5)} bind:this={bound[37]} />
	{#if read(4).length}
		<i id="45" transition:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(6))}</i>
	{/if}
	<d46.current p0={read(1)} p1={read(4)} p2={read(5)} bind:this={bound[46]} />
{/if}
