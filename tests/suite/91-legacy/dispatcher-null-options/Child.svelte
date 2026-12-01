<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	function go() {
		try {
			dispatch('message', 1, null);
			console.log('no error');
		} catch (e) {
			console.log(e instanceof TypeError);
		}
		console.log(dispatch('message', 2, 5));
	}
</script>

<button on:click={go}>x</button>
