<script>
	import Five from './Five.svelte';
	import One from './One.svelte';
	import Six from './Six.svelte';
	import { state } from './state.svelte.js';
</script>
{#if state.b}<One /><div><Five /></div>{:else}else<Six />{/if}
