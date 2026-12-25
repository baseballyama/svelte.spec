<script>
	let v = $state();
	let type = $state('a');
</script>

<input type={v} bind:value={v} />
<input type="a{v}" bind:value={v} />
<input {type} bind:this={v} />
<input type bind:this={v} />
<input type="" bind:value={v} bind:focused={v} />
<input type="number" bind:indeterminate={v} />
<div type={v} bind:focused={v}></div>
