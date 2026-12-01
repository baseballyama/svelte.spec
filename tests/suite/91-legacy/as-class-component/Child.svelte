<script>
	import { createEventDispatcher } from 'svelte';
	export let n = 0;
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => dispatch('x', n)}>{n}</button>
