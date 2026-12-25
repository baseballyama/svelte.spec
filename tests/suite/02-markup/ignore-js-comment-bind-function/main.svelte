<script>
	let v = $state('');
</script>

<input
	bind:value={
		/* svelte-ignore perf_avoid_nested_class */
		() => {
			class A {}
			return v ?? A;
		},
		(next) => (v = next)
	}
/>
