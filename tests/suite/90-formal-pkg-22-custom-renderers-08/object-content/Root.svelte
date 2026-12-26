<svelte:options customRenderer="./a.js" />
<script>
	import Item from './Item.svelte';
	import { handler } from './object.js';
	import { state } from './state.svelte.js';
</script>
x{state.s}<box u={state.u} w={state.w} onclick={handler} onpresscapture={handler}>{state.s}{#if state.b}<one u={state.w}></one>yes{:else}<two>{state.s}</two>{/if}</box>{#each state.l as i (i)}<Item {i} />{/each}
