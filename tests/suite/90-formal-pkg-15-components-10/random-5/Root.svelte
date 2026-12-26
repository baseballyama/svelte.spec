<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f1, f2, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C9_0 from './C9_0.svelte';
	import C9_1 from './C9_1.svelte';
	import C15_0 from './C15_0.svelte';
	import C15_1 from './C15_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d9 = {
		get current() {
			return [C9_0, C9_1][read(1)[0]];
		}
	};
	const d15 = {
		get current() {
			return [C15_0, C15_1][read(1)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
<i id="7" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(6))}
	<i id="8" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(6))}</i>
	{#if read(4).length}
		<d9.current p0={read(2)} p1={read(3)} p2={read(5)} bind:this={bound[9]} />
		{#if read(3).length}
			<i id="13" transition:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}</i>
		{/if}
	{/if}
	<i id="14" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}</i>
</i>
<d15.current p0={read(2)} p1={read(4)} p2={read(6)} bind:this={bound[15]} />
