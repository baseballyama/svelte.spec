<script>
	let c = $state(false);
	let v = $state('a');
</script>

<select MULTIPLE={c} bind:value={v}>
	<option>a</option>
</select>
