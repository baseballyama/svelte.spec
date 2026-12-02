<svelte:options customElement="ce-t-dispatcher-and-dom" />

<script>
	import { createEventDispatcher } from 'svelte';

	const dispatch = createEventDispatcher();
</script>

<button on:click={() => dispatch('custom', 'foo')}>bubble click</button>
