<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
</script>
{#if v === 'a'}<textarea value={w}>&lt;b>{w}<i></textarea>{:else}<p><textarea>{v}{w}</textarea></p>{/if}
