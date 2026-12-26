<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C22 from './C22.svelte';
	import C28_0 from './C28_0.svelte';
	import C28_1 from './C28_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c20 teardown'));
	const d28 = {
		get current() {
			return [C28_0, C28_1][p0[0]];
		}
	};
</script>

<i id="21" {@attach element}>{text(p2)}</i>
<C22 p0={p0} p1={p1} p2={p2} bind:this={bound[22]} />
<d28.current p0={p0} p1={p1} p2={p2} bind:this={bound[28]} />
