<script>
	import { blur } from 'svelte/transition';
	let show = $state(false);
	const linear = (t) => t;
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}
	<p in:blur={{ amount: 10, duration: 100, easing: linear }}>hello</p>
{/if}
