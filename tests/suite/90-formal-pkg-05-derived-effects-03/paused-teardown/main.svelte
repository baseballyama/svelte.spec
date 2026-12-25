<script>
	import { steps } from './shared.svelte.js';
	import Inner from './Inner.svelte';
	let show = $state(true);
</script>

{#each steps as step}<button onclick={() => typeof step === "function" && step()}></button>{/each}
<button id="hide" onclick={() => (show = false)}>hide</button>
{#if show}
	<Inner />
{/if}
