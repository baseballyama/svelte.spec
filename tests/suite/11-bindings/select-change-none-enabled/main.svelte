<script>
	let a = $state('none');
	let b = $state('none');
</script>

<select bind:value={a}>
	<option disabled>x</option>
	<option disabled>y</option>
</select>
<select bind:value={b}></select>
<output>{String(a)} {String(b)}</output>
