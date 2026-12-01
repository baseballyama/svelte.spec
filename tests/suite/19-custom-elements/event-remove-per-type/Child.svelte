<svelte:options customElement="ce-t-event-remove-type" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button onclick={() => { dispatch('a', 'a'); dispatch('b', 'b'); }}>go</button>
