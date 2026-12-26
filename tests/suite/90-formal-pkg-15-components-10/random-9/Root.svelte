<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f2, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
{#if read(3).length}
	<i id="15" transition:f2 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}</i>
	<i id="16" {@attach element}>{text(read(6))}
		<i id="17" {@attach element}>{text(read(6))}</i>
		{#if read(4).length}
			<i id="18" {@attach element}>{text(read(5))}</i>
		{/if}
	</i>
{/if}
