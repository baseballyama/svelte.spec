<script>
	let v0 = $state.raw(true);
	let v1 = $state.raw(1);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" multiple={v0}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="c" selected>t</option>
</select>
<select class="e" {...{ multiple: v0 }}>
	<option value="a">t</option>
	<option value="b">t</option>
</select>
<select class="e" {...(v1 ? { multiple: "" } : {})}>
	<option value="a" selected>t</option>
	<option value="b" selected>t</option>
</select>
