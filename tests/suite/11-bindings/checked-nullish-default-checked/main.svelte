<script>
	let a = $state();
	let b = $state(null);
	let c = $state(false);
</script>

<input type="checkbox" bind:checked={a} defaultChecked={true} />
<input type="checkbox" bind:checked={b} defaultChecked={true} />
<input type="checkbox" bind:checked={c} defaultChecked={true} />
<output>{String(a)} {String(b)} {String(c)}</output>
