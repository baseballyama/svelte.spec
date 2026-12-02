<script>
	import { slide } from 'svelte/transition';
	let show = $state(true);
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<span transition:slide={{ duration: 10 }}>inline</span>
{/if}
