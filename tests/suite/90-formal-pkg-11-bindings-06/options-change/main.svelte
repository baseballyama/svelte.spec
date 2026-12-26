<script>
	let v0 = $state.raw("c");
	let v1 = $state.raw(["a", "b"]);
	let v2 = $state.raw(["b", "c"]);
	let v3 = $state.raw(0);
	let v4 = $state.raw("w");

	export const get = () => [v0, v1, v2, v3, v4];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
	}
</script>

<select class="e" bind:value={v0}>
		{#each v1 as o (o)}<option value={o}>t</option>{/each}
		{#if v3}<option value="c" selected>t</option><option value="n">t</option>{/if}
	</select>
<select class="e" multiple bind:value={v2}>
		{#each v1 as o (o)}<option>{o}{""}</option>{/each}
		<option value={v4}>t</option>
	</select>
<select class="e" size="3" bind:value={v0}>
		{#each v1 as o (o)}<option selected>{o}{""}</option>{/each}
	</select>
