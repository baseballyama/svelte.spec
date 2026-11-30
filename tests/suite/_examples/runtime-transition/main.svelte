<script>
	import { fade } from 'svelte/transition';

	let visible = $state(true);
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:fade={{ duration: 100 }}>hello</p>
{/if}
