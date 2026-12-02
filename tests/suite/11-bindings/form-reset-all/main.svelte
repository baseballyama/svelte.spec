<script>
	let text = $state('text');
	let checkbox = $state(true);
	let radio = $state('a');
	let boxes = $state(['a']);
	let select = $state('a');

	$effect(() => {
		select = 'b';
	});
</script>

<p>{JSON.stringify({ text, checkbox, radio, boxes, select })}</p>
<form>
	<input bind:value={text} />
	<input type="checkbox" bind:checked={checkbox} />
	<input type="radio" name="radio" value="a" bind:group={radio} />
	<input type="radio" name="radio" value="b" bind:group={radio} />
	<input type="checkbox" name="checkbox" value="a" bind:group={boxes} />
	<input type="checkbox" name="checkbox" value="b" bind:group={boxes} />
	<select bind:value={select}>
		<option value="a">a</option>
		<option value="b">b</option>
	</select>
	<button type="button" onclick={(e) => e.target.form.reset()}>Reset</button>
</form>
