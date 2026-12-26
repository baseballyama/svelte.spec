<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C42 from './C42.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c41 teardown'));
</script>

<C42 p0={p0} p1={p1} p2={p2} bind:this={bound[42]} />
{#if p1.length}
	<i id="44" {@attach element}>{text(p2)}</i>
{/if}
