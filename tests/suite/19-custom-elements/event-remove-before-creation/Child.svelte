<svelte:options customElement="ce-t-event-remove-early" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button onclick={() => dispatch('greet', 'hi')}>go</button>
