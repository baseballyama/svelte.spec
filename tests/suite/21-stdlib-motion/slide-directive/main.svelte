<script>
	import { slide } from 'svelte/transition';
	let show = $state(true);
	const linear = (t) => t;
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<div style="height: 40px; padding-top: 10px" out:slide={{ duration: 120, easing: linear }}>content</div>
{/if}
