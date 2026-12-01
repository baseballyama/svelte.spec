<svelte:options runes />

<script module>
	let count = 0;
	export function increment() {
		count += 1;
	}
</script>

<p>{count}</p>
