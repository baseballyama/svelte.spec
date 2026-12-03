<script>
	import { createEventDispatcher } from 'svelte';
	export let name;
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => dispatch('ping', name)}>{name}</button>
