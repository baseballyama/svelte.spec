<svelte:options customElement="ce-t-dispatcher-dev" />

<script>
	import { createEventDispatcher } from 'svelte';

	const dispatch = createEventDispatcher();
</script>

<button onclick={() => dispatch('custom', { n: 1 })}>go</button>
