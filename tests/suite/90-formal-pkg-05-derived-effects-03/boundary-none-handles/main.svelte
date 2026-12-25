<script>
	import { steps } from './shared.svelte.js';
	import Inner from './Inner.svelte';
</script>

{#each steps as step}<button onclick={() => typeof step === "function" && step()}></button>{/each}
<svelte:boundary>
	<Inner />
</svelte:boundary>
