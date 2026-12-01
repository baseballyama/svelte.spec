<svelte:options customElement="ce-t-event-dispatcher" />

<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button onclick={() => dispatch('greet', 'hi')}>go</button>
