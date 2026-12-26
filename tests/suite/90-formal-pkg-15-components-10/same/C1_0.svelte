<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C5_0 from './C5_0.svelte';
	import C5_1 from './C5_1.svelte';

	let { p0, p1 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d5 = {
		get current() {
			return [C5_0, C5_1][p1[0]];
		}
	};
</script>

<i id="2" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p0)}</i>
<C3 p0={p0} bind:this={bound[3]} />
<d5.current p0={p0} bind:this={bound[5]} />
