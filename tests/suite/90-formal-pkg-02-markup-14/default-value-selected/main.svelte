<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw(["b", "c"]);
	let v2 = $state.raw("b");

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<form>
<select class="e" defaultValue={v0}>
	<option value="x">t</option>
	<option value="a">t</option>
	<option value="b" selected>t</option>
	<option value="c" selected>t</option>
</select>
<select class="e" defaultValue={v0}>
	<option value="b" selected>t</option>
	<option value="x">t</option>
	<option value="a">t</option>
</select>
<select class="e" defaultValue={v0}>
	<option value="x">t</option>
	<option value="a" selected>t</option>
	<option value="a" selected>t</option>
</select>
<select class="e" multiple defaultValue={v1}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="c" selected>t</option>
	<option value="d" selected>t</option>
</select>
<select class="e" defaultValue={v0}>
	<option value="a" selected>t</option>
	<option value="a">t</option>
	<option value="c" selected>t</option>
</select>
</form>
