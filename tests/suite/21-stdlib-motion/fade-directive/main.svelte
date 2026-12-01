<script>
	import { fade } from 'svelte/transition';
	let show = $state(true);
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<p transition:fade={{ duration: 100 }}>hello</p>
{/if}
