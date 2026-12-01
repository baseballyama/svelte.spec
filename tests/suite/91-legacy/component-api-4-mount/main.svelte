<script>
	import { createEventDispatcher } from 'svelte';
	export let value = 1;
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => dispatch('ping', value)}>{value}</button>
