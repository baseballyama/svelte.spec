<script>
	let v = $state('b');
	let xs = $state(['a', 'b']);
	let yes = $state(true);
	let sp = $state({ value: 'a' });
	let no = $state({ id: 'i' });
</script>

<select value={v}><optgroup label="g"><option value="b">t</option></optgroup>{#each xs as x}<option value={x}>t</option>{:else}{/each}{#if yes}<option>{v}</option>{:else}{/if}</select>
<select value={v} {...sp}>{#each xs as x}<option>{x}</option>{:else}{/each}</select>
<select><option>{v}</option><option selected value="a">t</option></select>
<select {...no}><option value={v}>t</option></select>
