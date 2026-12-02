<script>
	import { createEventDispatcher } from 'svelte';
	export let a = 0;
	export let b = 0;
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => dispatch('x', a + b)}>{a} {b}</button>
