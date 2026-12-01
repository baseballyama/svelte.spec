<script>
	let a = $state();
	let b = $state();
</script>

<select bind:value={a}>
	<option value="x">X</option>
	<option value="y">Y</option>
</select>
<select bind:value={b}>
	<option value="x">X</option>
	<option value="y" selected>Y</option>
</select>
<output>{a} {b}</output>
