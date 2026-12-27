<script>
	let v0 = $state.raw(["c", 1]);
	let v1 = $state.raw("x");

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" multiple value={v0}>
	<option value="a" selected>t</option>
	<option value={1}>t</option>
	<option value="1">t</option>
	<option value="c">t</option>
	<option value={1}>t</option>
	<option>c</option>
</select>
<select class="e" {...{ multiple: true, value: v0, title: v1 }}>
	<option value="a">t</option>
	<option value={1}>t</option>
	<option value="c">t</option>
</select>
