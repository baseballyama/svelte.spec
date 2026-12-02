<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button on:click|once={() => dispatch('ping', 1)}>ping</button>
<a href="#x" on:click|preventDefault on:click>link</a>
