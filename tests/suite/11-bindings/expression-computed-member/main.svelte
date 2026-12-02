<script>
	let list = $state(['a', 'b']);
	let i = $state(0);
	let obj = $state({ a: { b: '' } });
</script>

<input bind:value={list[i + 1]} />
<input bind:value={(obj).a.b} />
<input bind:value={obj['a']['b']} />
