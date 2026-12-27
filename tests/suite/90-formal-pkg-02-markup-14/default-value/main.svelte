<script>
	let v0 = $state.raw("b");
	let v1 = $state.raw(["a", "c"]);
	let v2 = $state.raw("a");
	let v3 = $state.raw("c");
	let v4 = $state.raw(undefined);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
	}
</script>

<form>
<select class="e" defaultValue={v0}>
	<option value="a">t</option>
	<option value="b">t</option>
	<option value="c">t</option>
	<option value="b">t</option>
</select>
<select class="e" multiple defaultValue={v1}>
	<option value="a">t</option>
	<option value="b">t</option>
	<option value="c">t</option>
</select>
<select class="e" defaultValue={v0} value={v2}>
	<option value="a">t</option>
	<option value="b">t</option>
	<option value="c">t</option>
</select>
<select class="e" {...{ defaultValue: v3, title: v3 }}>
	<option value="a">t</option>
	<option value="b">t</option>
	<option value="c">t</option>
</select>
<select class="e" value={v4} defaultValue="b">
	<option value="a">t</option>
	<option value="b">t</option>
</select>
<select class="e" defaultValue={"none"}>
	<option value="a" disabled>t</option>
	<option value="b">t</option>
</select>
</form>
