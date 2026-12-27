<script>
	let v0 = $state.raw("b");
	let v1 = $state.raw("t");
	let v2 = $state.raw(1);
	let v3 = $state.raw(["a", "b"]);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
	}
</script>

<select class="e" {...{ value: v0, title: v1 }}>
	<option value="a" selected>t</option>
	<option value="b">t</option>
	<option value="c">t</option>
</select>
<select class="e" value={"a"} {...{ value: v0 }}>
	{#each v3 as o (o)}<option value={o}>t</option>{/each}
</select>
<select class="e" {...{ value: v0 }} value={"a"}>
	<option value="a">t</option>
	<option value="b">t</option>
</select>
<select class="e" {...(v2 ? { value: v0, id: "i" } : {})}>
	<option value="a">t</option>
	<option value="b">t</option>
</select>
