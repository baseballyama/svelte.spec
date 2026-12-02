<script>
	let text = $state('t');
	let checked = $state(true);
	let radio = $state('b');
	let boxes = $state(['a']);
	let single = $state('y');
	let many = $state(['x']);
</script>

<input bind:value={text} />
<input type="checkbox" bind:checked />
<input type="radio" bind:group={radio} value="a" />
<input type="radio" bind:group={radio} value="b" />
<input type="checkbox" bind:group={boxes} value="a" />
<input type="checkbox" bind:group={boxes} value="b" />
<select bind:value={single}><option>x</option><option>y</option></select>
<select multiple bind:value={many}><option>x</option><option>y</option></select>
<output>{text} {checked} {radio} {boxes.join('+')} {single} {many.join('+')}</output>
