<script>
	let d = $state('b');
	let u = $state(undefined);
	let a = $state('a');
	let n = $state(null);
	let xs = $state(['a', 'b']);
</script>

<select defaultValue={d}><option value="a">t</option><option value={d}>t</option><option value="c">t</option></select>
<select defaultValue="a"><option value="a">t</option><option value={d}>t</option><option value="c">t</option></select>
<select multiple defaultValue={xs}><option value="a">t</option><option value={d}>t</option><option value="c">t</option></select>
<select defaultValue={d} value={u}><option value="a">t</option><option value={d}>t</option><option value="c">t</option></select>
<select value={a} defaultValue={d}><option value="a">t</option><option value={d}>t</option><option value="c">t</option></select>
<select value={n} defaultValue={d}><option value="a">t</option><option value={d}>t</option><option value="c">t</option></select>
