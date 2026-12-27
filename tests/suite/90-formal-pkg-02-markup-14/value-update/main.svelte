<script>
	let v0 = $state.raw("c");
	let v1 = $state.raw(["a", "b"]);
	let v2 = $state.raw(0);
	let v3 = $state.raw("w");
	let v4 = $state.raw(["b", "c"]);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
	}
</script>

<select class="e" value={v0}>
	{#each v1 as o (o)}<option value={o}>t</option>{/each}
	{#if v2}<option value="c" selected>t</option><option value="n">t</option>{/if}
</select>
<select class="e" value={v0}>
	{#each v1 as o (o)}<option>{o}</option>{/each}
	<option value={v3}>t</option>
</select>
<select class="e" size="3" value={v0}>
	{#each v1 as o (o)}<option value={o}>t</option>{/each}
</select>
<select class="e" multiple value={v4}>
	{#each v1 as o (o)}<option value={o}>t</option>{/each}
	<option value={v3} selected>t</option>
</select>
