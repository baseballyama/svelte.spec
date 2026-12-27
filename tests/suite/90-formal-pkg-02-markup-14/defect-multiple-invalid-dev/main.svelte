<script>
	let v0 = $state.raw("b");
	let v1 = $state.raw(["a"]);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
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
