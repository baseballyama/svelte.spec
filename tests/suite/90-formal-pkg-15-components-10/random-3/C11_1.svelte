<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f1, log, number, text } from './page.svelte.js';
	import C16_0 from './C16_0.svelte';
	import C16_1 from './C16_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c11 teardown'));
	const d16 = {
		get current() {
			return [C16_0, C16_1][p0[0]];
		}
	};
</script>

<i id="15" transition:f1|global onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
<d16.current p0={p0} p1={p1} p2={p2} bind:this={bound[16]} />
