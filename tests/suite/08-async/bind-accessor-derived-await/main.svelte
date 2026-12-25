<script>
	let p = $state(Promise.resolve("a"));
	let value = $state("");
</script>

<input
	bind:value={
		() => value,
		async (v) => {
			const suffix = $derived(await p);
			value = v + suffix;
		}
	}
/>
