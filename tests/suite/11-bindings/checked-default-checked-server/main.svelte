<script>
	let a = $state();
	let b = $state(false);
</script>

<form>
	<input type="checkbox" bind:checked={a} defaultChecked={true} />
	<input type="checkbox" bind:checked={b} defaultChecked={true} />
</form>
