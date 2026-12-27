<script>
	let v0 = $state.raw(["a", "y", "z"]);
	let v1 = $state.raw("b");

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" defaultValue={v1}>
	{#each v0 as o (o)}<option value={o}>t</option>{/each}
</select>
<select class="e" size="3" defaultValue={v1}>
	{#each v0 as o (o)}<option value={o}>t</option>{/each}
</select>
