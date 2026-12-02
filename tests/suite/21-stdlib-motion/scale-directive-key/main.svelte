<script>
	import { scale } from 'svelte/transition';
	let n = $state(0);
	const linear = (t) => t;
</script>

<button onclick={() => n++}>next</button>
{#key n}
	<p transition:scale={{ start: 0.5, duration: 100, easing: linear }}>{n}</p>
{/key}
