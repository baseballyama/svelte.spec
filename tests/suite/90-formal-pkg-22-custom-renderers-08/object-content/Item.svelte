<svelte:options customRenderer="./a.js" />
<script>
	import { handler } from './object.js';
	import { state } from './state.svelte.js';
	let { i } = $props();
</script>
<item u={i} onclick={handler}>{i}</item>{#if state.b}{state.s}{/if}
