<script>
	import { createEventDispatcher } from 'svelte';
	export let name = 'x';
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => dispatch('hello', name)}>{name}</button>
