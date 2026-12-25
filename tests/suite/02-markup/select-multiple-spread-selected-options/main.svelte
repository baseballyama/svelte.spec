<script>
	let { multiple = true } = $props();
</script>

<select {...{ multiple }}>
	<option selected>a</option>
	<option selected>b</option>
	<option>c</option>
</select>
<select {...{ multiple }}>
	<option>a</option>
	<option>b</option>
</select>
