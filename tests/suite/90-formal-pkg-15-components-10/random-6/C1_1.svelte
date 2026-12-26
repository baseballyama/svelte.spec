<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, event, f0, log, number, text } from './page.svelte.js';
	import C19_0 from './C19_0.svelte';
	import C19_1 from './C19_1.svelte';
	import C24_0 from './C24_0.svelte';
	import C24_1 from './C24_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
	const d19 = {
		get current() {
			return [C19_0, C19_1][p0[0]];
		}
	};
	const d24 = {
		get current() {
			return [C24_0, C24_1][p0[0]];
		}
	};
</script>

<d19.current p0={p0} p1={p1} p2={p2} bind:this={bound[19]} />
<d24.current p0={p0} p1={p1} p2={p2} bind:this={bound[24]} />
<i id="32" transition:f0 onintrostart={event} onintroend={event} onoutrostart={event} onoutroend={event} {@attach element}>{text(p2)}</i>
