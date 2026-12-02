<script>
	let value = $state();
</script>

<form>
	<input type="number" defaultValue="5" bind:value />
	<button type="button" onclick={() => (value = 7)}>seven</button>
	<button type="button" onclick={(e) => e.currentTarget.form.reset()}>reset</button>
</form>
<output>{typeof value}:{value}</output>
