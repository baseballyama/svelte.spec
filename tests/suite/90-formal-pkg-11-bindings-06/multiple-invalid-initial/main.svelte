<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw(null);
	let v2 = $state.raw(["a", "b"]);

	export const get = () => [v0, v1, v2];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<select class="e" multiple bind:value={v0}>
		{#each v2 as o (o)}<option value={o}>t</option>{/each}
		<option value="s" selected>t</option>
	</select>
<select class="e" multiple bind:value={v1}>
		{#each v2 as o (o)}<option value={o}>t</option>{/each}
		<option value="s" selected>t</option>
	</select>
