<script>
	import { fade } from 'svelte/transition';

	let first = $state(true);
	let element = $state();
</script>

<button onclick={() => (first = !first)}>toggle</button>

{#if first}
	<p bind:this={element} out:fade={{ duration: 100 }}>first</p>
{:else}
	<p bind:this={element}>second</p>
{/if}

<output>{element?.textContent}</output>
