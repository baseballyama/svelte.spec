<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	function click() {
		try {
			console.log('result', dispatch('click'));
		} catch (error) {
			console.log('error');
		}
	}
</script>

<button on:click={click}>x</button>
