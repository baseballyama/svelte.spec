<script>
	let value = $state(null);
</script>

<select bind:value={value} defaultValue="b"><option value="a">a</option><option value="b">b</option><option value="c">c</option></select>
