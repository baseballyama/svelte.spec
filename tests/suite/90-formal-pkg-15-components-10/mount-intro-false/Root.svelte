<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, f1, log, number, read, text } from './page.svelte.js';
	import C12 from './C12.svelte';
	import C17 from './C17.svelte';
	import C19_0 from './C19_0.svelte';
	import C19_1 from './C19_1.svelte';
	import C3_0 from './C3_0.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d19 = {
		get current() {
			return [C19_0, C19_1][read(2)[0]];
		}
	};
	const d3 = {
		get current() {
			return [C3_0][read(3)[0]];
		}
	};
</script>

<i id="1" out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
<i id="10" out:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}
	<i id="11" transition:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
</i>
<C12 p0={read(0)} bind:this={bound[12]} />
<i id="14" in:f1 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
{#if read(1).length}
	<i id="15" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
	<i id="16" transition:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(0))}</i>
	<C17 p0={read(0)} bind:this={bound[17]} />
{/if}
<d19.current p0={read(0)} bind:this={bound[19]} />
<d3.current p0={read(0)} bind:this={bound[3]} />
