<script>
	import { fade } from 'svelte/transition';
	let show = true;
</script>

<button on:click={() => (show = !show)}>toggle</button>
{#if show}
	<p style="opacity: 0.5" transition:fade={{ duration: 100 }}>hello</p>
{/if}
