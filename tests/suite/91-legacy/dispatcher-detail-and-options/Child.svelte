<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	function go() {
		dispatch('e');
		dispatch('e', null, { bubbles: true });
		dispatch('e', 0, 5);
	}
</script>

<button on:click={go}>x</button>
