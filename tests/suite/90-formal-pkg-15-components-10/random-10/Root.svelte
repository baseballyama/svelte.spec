<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C37 from './C37.svelte';
	import C47 from './C47.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
{#if read(4).length}
	<C37 p0={read(2)} p1={read(4)} p2={read(5)} bind:this={bound[37]} />
{/if}
<i id="45" {@attach element}>{text(read(6))}
	<i id="46" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(6))}</i>
	<C47 p0={read(0)} p1={read(4)} p2={read(6)} bind:this={bound[47]} />
</i>
