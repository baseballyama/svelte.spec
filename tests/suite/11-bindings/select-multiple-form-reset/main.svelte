<script>
	let v = $state(['a']);
</script>

<form>
	<select multiple bind:value={v} defaultValue={['b', 'c']}>
		<option>a</option>
		<option>b</option>
		<option>c</option>
	</select>
</form>
<output>{JSON.stringify(v)}</output>
