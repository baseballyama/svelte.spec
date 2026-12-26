<svelte:options customRenderer="./a.js" />
<script>
	import One from './One.svelte';
	import Three from './Three.svelte';
	import { state } from './state.svelte.js';
</script>
{#each state.l as i (i)}{#if state.b}{i}<One i={i} s={state.s} b={state.b} />{/if}<svelte:boundary><Three s={state.s} />{#snippet failed(error)}failed{/snippet}</svelte:boundary>{/each}
