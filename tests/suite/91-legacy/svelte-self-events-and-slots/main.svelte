<script>
	import { createEventDispatcher } from 'svelte';
	export let depth = 0;
	const dispatch = createEventDispatcher();
</script>

{#if depth < 2}
	<svelte:self depth={depth + 1} on:leaf on:leaf={() => console.log('seen at', depth)} let:level>
		<i>{level}</i>
	</svelte:self>
{:else}
	<button on:click={() => dispatch('leaf', depth)}>leaf</button>
{/if}
<slot level={depth} />
