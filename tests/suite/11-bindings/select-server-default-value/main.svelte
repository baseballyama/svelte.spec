<script>
	let a = $state();
	let b = $state('x');
</script>

<select bind:value={a} defaultValue="y">
	<option>x</option>
	<option>y</option>
</select>
<select bind:value={b} defaultValue="y">
	<option>x</option>
	<option>y</option>
</select>
