<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw(undefined);
	let v2 = $state.raw(null);
	let v3 = $state.raw(undefined);
	let v4 = $state.raw(["a", "c"]);
	let v5 = $state.raw(["b", "c"]);
	let v6 = $state.raw("b");
	let v7 = $state.raw(["a", "b", "c"]);
	let v8 = $state.raw(undefined);

	export const get = () => [v0, v1, v2, v3, v4, v5, v6, v7, v8];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
		if (i === 5) v5 = v;
		if (i === 6) v6 = v;
		if (i === 7) v7 = v;
		if (i === 8) v8 = v;
	}
</script>

<select class="e" bind:value={v0} defaultValue={v6}>
		{#each v7 as o (o)}<option value={o}>t</option>{/each}
	</select>
<select class="e" bind:value={v1} defaultValue={v6}>
		{#each v7 as o (o)}<option value={o}>t</option>{/each}
		<option value="b">t</option>
	</select>
<select class="e" bind:value={v2} defaultValue="b">
		<option value="a">t</option>
		<option value="b">t</option>
	</select>
<select class="e" bind:value={v3} defaultValue="none">
		<option value="a" disabled>t</option>
		<option value="b">t</option>
	</select>
<select class="e" multiple bind:value={v4} defaultValue={v5}>
		{#each v7 as o (o)}<option value={o}>t</option>{/each}
	</select>
<select class="e" bind:value={v8} defaultValue="b">
		<option value="a" selected>t</option>
		<option>b</option>
	</select>
