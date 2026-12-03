<svelte:options runes />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	let n = $state(0);
</script>

<button onclick={() => dispatch('ping', ++n)}>x</button>
