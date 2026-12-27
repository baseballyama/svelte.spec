<script>
	let v0 = $state.raw(2);
	let v1 = $state.raw(1);
	let v2 = $state.raw("x");

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<select class="e" value={v0}>
	<option>a</option>
	<option>{v1}</option>
</select>
<select class="e" value={"yb"}>
	<option>a</option>
	<option>{v2}b</option>
</select>
