<script>
	let v0 = $state.raw(null);
	let v1 = $state.raw(5);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" multiple value={v0}>
	<option value="a">t</option>
	<option value="b">t</option>
</select>
<select class="e" multiple {...{ value: v1 }}>
	<option value="a">t</option>
	<option value="b">t</option>
</select>
