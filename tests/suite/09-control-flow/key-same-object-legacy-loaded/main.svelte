<script>
	// importing a legacy-mode component loads the legacy runtime; this component has no component
	// context of its own (no effect, no props), and is still in runes mode
	import Legacy from './Legacy.svelte';

	const object = {};
	let count = $state(0);
</script>

<button onclick={() => count++}>{count}</button>

{#key (count, object)}
	<p>content</p>
{/key}
