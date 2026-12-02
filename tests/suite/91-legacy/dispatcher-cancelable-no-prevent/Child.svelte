<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => console.log(dispatch('a', 1, { cancelable: true }), dispatch('b', 1, { cancelable: false }))}>x</button>
