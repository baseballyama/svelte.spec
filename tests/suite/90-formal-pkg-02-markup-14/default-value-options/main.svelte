<script>
	let v0 = $state.raw(["a"]);
	let v1 = $state.raw("c");
	let v2 = $state.raw(["b", "c"]);
	let v3 = $state.raw("x");

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
	}
</script>

<select class="e" defaultValue={v1}>
	<option value="z">t</option>
	{#each v0 as o (o)}<option value={o}>t</option>{/each}
	<option value={v3}>t</option>
</select>
<select class="e" multiple defaultValue={v2}>
	<option value="z">t</option>
	{#each v0 as o (o)}<option value={o}>t</option>{/each}
</select>
