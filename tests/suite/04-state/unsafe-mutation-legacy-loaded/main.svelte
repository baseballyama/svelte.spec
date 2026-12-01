<script>
	// importing a legacy-mode component loads the legacy runtime; this component has no
	// component context of its own (no effect, no props), and is still in runes mode
	import Legacy from './Legacy.svelte';

	let count = $state(0);
	let other = $state(0);
	let doubled = $derived.by(() => {
		other = count;
		return count * 2;
	});
	const initial = doubled;
</script>

<p>{initial}</p>
