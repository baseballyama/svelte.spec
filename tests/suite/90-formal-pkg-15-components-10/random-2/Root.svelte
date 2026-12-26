<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f1, f3, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C18_0 from './C18_0.svelte';
	import C18_1 from './C18_1.svelte';
	import C28_0 from './C28_0.svelte';
	import C28_1 from './C28_1.svelte';
	import C33 from './C33.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d18 = {
		get current() {
			return [C18_0, C18_1][read(2)[0]];
		}
	};
	const d28 = {
		get current() {
			return [C28_0, C28_1][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
{#if read(3).length}
	<d18.current p0={read(2)} p1={read(4)} p2={read(5)} bind:this={bound[18]} />
{/if}
<i id="24" transition:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(6))}
	{#if read(4).length}
		<i id="25" transition:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}
			<i id="26" in:f3|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}</i>
			<i id="27" {@attach element}>{text(read(5))}</i>
		</i>
	{/if}
	{#if read(3).length}
		<d28.current p0={read(0)} p1={read(4)} p2={read(6)} bind:this={bound[28]} />
		<C33 p0={read(1)} p1={read(4)} p2={read(5)} bind:this={bound[33]} />
	{/if}
</i>
