<script>
	let value = $state('a');
	let d = $state('b');
</script>

<button onclick={() => (d = 'c')}>d</button>
<select {value} defaultValue="b">
	<option value="a">A</option>
	<option value="b">B</option>
</select>
<select defaultValue={d}><option>a</option><option>b</option><option>c</option></select>
