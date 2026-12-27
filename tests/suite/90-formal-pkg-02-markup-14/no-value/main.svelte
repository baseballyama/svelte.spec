<script>
	let v0 = $state.raw(["a", "b"]);
	let v1 = $state.raw("t");
	let v2 = $state.raw(0);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<select class="e" {...{ title: v1 }}>
	{#each v0 as o (o)}<option value={o}>t</option>{/each}
	{#if v2}<option value="s" selected>t</option>{/if}
</select>
<select class="e" {...{ id: "i", value: undefined }}>
	<option value="d" disabled>t</option>
	{#each v0 as o (o)}<option value={o}>t</option>{/each}
</select>
<select class="e" {...{ title: v1 }}>
	<option value="p">t</option>
	<option value="q" selected>t</option>
	<option value="r" selected>t</option>
</select>
<select class="e" multiple {...{ title: v1 }}>
	{#each v0 as o (o)}<option value={o}>t</option>{/each}
	<option value="s" selected>t</option>
</select>
