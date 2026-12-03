<script>
	let value = $state(["a"]);
</script>

<select multiple bind:value={value}><option value="a">a</option><option value="b">b</option><option value="c">c</option></select>
