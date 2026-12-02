<script>
	import { draw } from 'svelte/transition';
	let show = $state(false);
	const linear = (t) => t;
</script>

<button onclick={() => (show = !show)}>toggle</button>
<svg>
	{#if show}
		<path d="M0 0 L100 0" style="stroke-linecap: butt" in:draw={{ duration: 100, easing: linear }} />
	{/if}
</svg>
