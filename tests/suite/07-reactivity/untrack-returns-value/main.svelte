<svelte:options runes />

<script>
	import { untrack } from 'svelte';
	const result = untrack(() => 42);
	const none = untrack(() => {});
</script>

<p>{result} {typeof none}</p>
