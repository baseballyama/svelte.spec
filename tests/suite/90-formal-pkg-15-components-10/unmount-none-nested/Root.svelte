<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, read, text } from './page.svelte.js';
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d2 = {
		get current() {
			return [C2_0, C2_1][read(1)[0]];
		}
	};
</script>

{#if read(1).length}
	<i id="1" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
	<d2.current p0={read(0)} bind:this={bound[2]} />
{/if}
<i id="4" in:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
