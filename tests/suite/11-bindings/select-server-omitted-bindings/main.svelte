<script>
	let v = $state('a');
	let w = $state(5);
	let f = $state(true);
	let el = $state('x');
</script>

<select bind:value={v} bind:clientWidth={w} bind:focused={f} bind:this={el}>
	<option>a</option>
	<option>b</option>
</select>
