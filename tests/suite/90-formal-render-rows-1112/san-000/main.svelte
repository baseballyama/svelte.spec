<script>
	let v = $state("a\nb");
	globalThis.__get = () => v;
</script>

<input bind:value={v} />
