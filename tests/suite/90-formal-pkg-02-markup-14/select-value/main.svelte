<script>
	let v0 = $state.raw("b");
	let v1 = $state.raw(null);
	let v2 = $state.raw("zz");
	let v3 = $state.raw("t");

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
	}
</script>

<select class="e" value={v0} title={v3}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="b">t</option>
	<option value="c" disabled>t</option>
</select>
<select class="e" value={v1}>
	<option value="a" selected>t</option>
	<option value="">t</option>
</select>
<select class="e" value={v2}>
	<option value="a">t</option>
	<option value="b" selected>t</option>
</select>
<select class="e" value="b">
	<option value="a">t</option>
	<option value="b">t</option>
	<option value={1}>t</option>
</select>
<select class="e" value="none">
	<option value="a">t</option>
</select>
