<script>
	let v0 = $state.raw(false);
	let v1 = $state.raw(["b", "c"]);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" multiple={v0}>
	<option value="a">t</option>
	<option value="b" selected>t</option>
	<option value="c">t</option>
</select>
<select class="e" {...{ multiple: v0, id: "i" }}>
	<option value="a" selected>t</option>
	<option value="b" selected>t</option>
</select>
<select class="e" multiple={v0}>
	<option value="a">t</option>
	<option value="b">t</option>
</select>
<select class="e" multiple={v0} value={v1}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="c">t</option>
</select>
