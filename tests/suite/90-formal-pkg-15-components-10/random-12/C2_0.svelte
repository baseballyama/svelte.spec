<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C4 from './C4.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c2 teardown'));
</script>

<i id="3" {@attach element}>{text(p2)}</i>
<C4 p0={p0} p1={p1} p2={p2} bind:this={bound[4]} />
