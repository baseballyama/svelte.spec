<script>
	import { createEventDispatcher } from 'svelte';
	function make() {
		createEventDispatcher();
	}
</script>

<button on:click={make}>x</button>
