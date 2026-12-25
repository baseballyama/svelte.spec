<svelte:options runes />

<script>
	import state from './state.js';

	// svelte-ignore store_rune_conflict
	const x = $state(0);
</script>

<p>{x}</p>
