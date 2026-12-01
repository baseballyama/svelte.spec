<script>
	let text = $state('');
	let checked = $state(false);
</script>

<form onreset={(e) => e.preventDefault()}>
	<input bind:value={text} defaultValue="d" />
	<input type="checkbox" bind:checked defaultChecked={true} />
</form>
<output>{text} {checked}</output>
