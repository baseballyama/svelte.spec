<svelte:options runes />

<script>
	import state from './state.js';
</script>

<!-- svelte-ignore store_rune_conflict -->
<p>{$state(0)}</p>
