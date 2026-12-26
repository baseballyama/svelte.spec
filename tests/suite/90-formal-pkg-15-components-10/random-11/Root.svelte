<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, read, text } from './page.svelte.js';
	import C1_0 from './C1_0.svelte';
	import C1_1 from './C1_1.svelte';
	import C21_0 from './C21_0.svelte';
	import C21_1 from './C21_1.svelte';
	import C53_0 from './C53_0.svelte';
	import C53_1 from './C53_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d1 = {
		get current() {
			return [C1_0, C1_1][read(0)[0]];
		}
	};
	const d21 = {
		get current() {
			return [C21_0, C21_1][read(1)[0]];
		}
	};
	const d53 = {
		get current() {
			return [C53_0, C53_1][read(2)[0]];
		}
	};
</script>

<d1.current p0={read(1)} p1={read(3)} p2={read(5)} bind:this={bound[1]} />
<d21.current p0={read(2)} p1={read(4)} p2={read(5)} bind:this={bound[21]} />
<i id="52" transition:f0|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(read(5))}
	<d53.current p0={read(0)} p1={read(3)} p2={read(6)} bind:this={bound[53]} />
</i>
