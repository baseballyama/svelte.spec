<script>
	let v = $state("x\r\ny\n");
	globalThis.__get = () => v;
</script>

<input bind:value={v} />
