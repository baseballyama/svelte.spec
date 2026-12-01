<svelte:options runes />
<script>
	import { createBubbler } from 'svelte/legacy';
	const bubble = createBubbler();
</script>

<button onclick={bubble('click')}>x</button>
