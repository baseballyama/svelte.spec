<script>
	let label = $state('hello');
</script>

<select>
	<option value="a"><span>{label}</span> {label}</option>
	<option value="b">Plain text</option>
</select>
<p>{label}</p>
<button onclick={() => (label = 'changed')}>go</button>
