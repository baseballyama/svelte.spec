<script>
	let canvas;
	let ok = 'no';
	import { onMount } from 'svelte';
	onMount(() => {
		ok = canvas.tagName;
	});
</script>

<canvas bind:this={canvas}></canvas>
<p>{ok}</p>
