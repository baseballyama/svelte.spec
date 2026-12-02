<script>
	let v = $state('b');
</script>

<select bind:value={v}>
	<optgroup label="x"><option>a</option><option>b</option></optgroup>
	<optgroup label="y"><option>c</option></optgroup>
</select>
<button onclick={() => (v = 'c')}>c</button>
<output>{v}</output>
