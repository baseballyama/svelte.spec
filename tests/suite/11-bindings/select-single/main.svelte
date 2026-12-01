<script>
	let selected = $state('b');
</script>

<select bind:value={selected}>
	<option value="a">A</option>
	<option value="b">B</option>
	<option>c</option>
</select>
<button onclick={() => (selected = 'c')}>c</button>
<button onclick={() => (selected = 'zzz')}>none</button>
<output>{String(selected)}</output>
