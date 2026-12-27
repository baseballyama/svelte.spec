<script>
	let v0 = $state.raw("b");
	let v1 = $state.raw(["a", "b"]);
	let v2 = $state.raw(0);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<select class="e" value={v0}>
	{#each v1 as o (o)}<option value={o}>t</option>{/each}
	{#if v2}<option value="s" selected>t</option>{/if}
</select>
<select class="e" value={v0}>
	{#each v1 as o (o)}<option value={o}>t</option>{/each}
	{#if v2}<option value={undefined}>t</option><option value={undefined}>t</option>{/if}
</select>
