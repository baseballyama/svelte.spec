<script>
	import { name, steps } from './shared.svelte.js';
	import Inner from './Inner.svelte';
</script>

{#each steps as step}<button onclick={() => typeof step === "function" && step()}></button>{/each}
<svelte:boundary>
	<svelte:boundary>
		<Inner />
		{#snippet failed(e)}<p>boundary 1: {name(e)}</p>{/snippet}
	</svelte:boundary>
	{#snippet failed(e)}<p>boundary 0: {name(e)}</p>{/snippet}
</svelte:boundary>
