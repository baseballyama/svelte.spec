<script>
	let a = $state('x');
	let b = $state();
</script>

<form>
	<select bind:value={a} defaultValue="y">
		<option>x</option>
		<option>y</option>
		<option>z</option>
	</select>
	<select bind:value={b} defaultValue="z">
		<option>x</option>
		<option>y</option>
		<option>z</option>
	</select>
</form>
<output>{a} {b}</output>
