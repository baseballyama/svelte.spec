<script>
	import { flags } from './lib.svelte.js';
	let { onclick, onping } = $props();
</script>

<div id="a" {onping}>
	{#if flags.g0}
		<div id="b"></div>
	{:else}
		<div id="c" onclick={() => { console.log("own"); flags.g1 = !flags.g1; }}></div>
	{/if}
	{#if flags.g1}
		<div id="d" {onclick}></div>
	{/if}
</div>
