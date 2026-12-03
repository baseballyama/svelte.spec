<script module>
	import './setup.js';
</script>

<script>
	const D = (globalThis.__dim = { sets: [] });
	let show = $state(true);
</script>

{#if show}<div bind:contentBoxSize={null, (v) => D.sets.push(v)}></div>{/if}
<button onclick={() => (show = false)}>destroy</button>
