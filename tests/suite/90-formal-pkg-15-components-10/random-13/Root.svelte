<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f3, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C38 from './C38.svelte';
	import C61_0 from './C61_0.svelte';
	import C61_1 from './C61_1.svelte';
	import C71_0 from './C71_0.svelte';
	import C71_1 from './C71_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d61 = {
		get current() {
			return [C61_0, C61_1][read(0)[0]];
		}
	};
	const d71 = {
		get current() {
			return [C71_0, C71_1][read(0)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
<i id="37" out:f3 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}</i>
<C38 p0={read(0)} p1={read(4)} p2={read(5)} bind:this={bound[38]} />
<i id="60" {@attach element}>{text(read(5))}
	<d61.current p0={read(1)} p1={read(4)} p2={read(5)} bind:this={bound[61]} />
	<d71.current p0={read(1)} p1={read(4)} p2={read(6)} bind:this={bound[71]} />
</i>
