<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button on:click={() => dispatch('select', { selection: 'foo' })}>foo</button>
<button on:click={() => dispatch('select', { selection: 'bar' })}>bar</button>
