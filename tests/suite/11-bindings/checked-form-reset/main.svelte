<script>
	let a = $state(false);
	let b = $state(false);
</script>

<form>
	<input type="checkbox" bind:checked={a} defaultChecked={true} />
	<input type="checkbox" bind:checked={b} />
</form>
<output>{a} {b}</output>
