<script>
	let v = $state("abc");
	globalThis.__get = () => v;
</script>

<input type="number" bind:value={v} />
