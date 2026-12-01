<script>
	let a = $state();
	let b = $state('given');
</script>

<form>
	<input bind:value={a} defaultValue="fallback" />
	<input bind:value={b} defaultValue="fallback" />
</form>
<output>{a} {b}</output>
