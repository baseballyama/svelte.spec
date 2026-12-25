<script>
	let n = $state(null);
	let u = $state(undefined);
	let d = $state(0);
</script>

<input bind:value={u} defaultValue="text" />
<input defaultValue={d} bind:value={n} />
