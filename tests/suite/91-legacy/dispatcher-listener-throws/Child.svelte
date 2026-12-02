<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	function go() {
		try {
			dispatch('e');
		} catch (error) {
			console.log('caught', error.message);
		}
	}
</script>

<button on:click={go}>x</button>
