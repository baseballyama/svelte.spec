<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
	function go() {
		const r = dispatch('message', { text: 'hi' });
		console.log('returned', r);
	}
</script>

<button on:click={go}>x</button>
