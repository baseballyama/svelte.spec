<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => console.log(dispatch('a', null, { cancelable: true }), dispatch('b', null, { cancelable: false }), dispatch('none'))}>x</button>
