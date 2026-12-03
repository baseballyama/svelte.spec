<script>
	let defaultValue = $state('b');
	let multipleDefault = $state(/** @type {string[] | undefined} */ (['a', 'c']));
	let options = $state(['a']);
</script>

<form>
	<select {defaultValue}>
		<option value="a">A</option>
		<option value="b">B</option>
		<option value="c">C</option>
	</select>

	<select defaultValue="b">
		{#each options as option}
			<option value={option}>{option}</option>
		{/each}
	</select>

	<select defaultvalue="b">
		<option value="a">A</option>
		<option value="b">B</option>
	</select>

	<select {...{ defaultValue: 'b' }} defaultValue="a">
		<option value="a">A</option>
		<option value="b">B</option>
	</select>

	<select multiple defaultValue={multipleDefault}>
		<option value="a">A</option>
		<option value="b">B</option>
		<option value="c">C</option>
	</select>

	<input type="reset" value="Reset" />
	<button type="button" class="update" onclick={() => (defaultValue = 'a')}>Update defaults</button>
	<button type="button" class="add" onclick={() => options.push('b')}>Add option</button>
	<button type="button" class="clear" onclick={() => (multipleDefault = undefined)}>Clear defaults</button>
</form>
