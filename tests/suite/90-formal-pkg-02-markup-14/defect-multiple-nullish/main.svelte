<script>
	let v0 = $state.raw(null);
	let v1 = $state.raw(["a"]);
	let v2 = $state.raw(["c"]);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<select class="e" multiple value={v0}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="c" selected>t</option>
</select>
<select class="e" multiple value={v1}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="c" selected>t</option>
</select>
<select class="e" multiple {...{ value: v2 }}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="c" selected>t</option>
</select>
