<script>
	let v0 = $state('v');
	let v1 = $state('');
	let v2 = $state(0);
	let v3 = $state(false);
	let n = $state(null);
	let u = $state(undefined);
	let d = $state('dflt');
</script>

<input bind:value={v0} defaultValue="text" />
<input defaultValue={d} bind:value={v1} />
<input bind:value={v2} defaultValue="text" />
<input defaultValue={d} bind:value={v3} />
<input bind:value={u} defaultValue={n} />
