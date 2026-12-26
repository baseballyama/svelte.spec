<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw("a");
	let v2 = $state.raw(["a"]);
	let v3 = $state.raw("v1");
	let v4 = $state.raw("b");
	let v5 = $state.raw("w");

	export const get = () => [v0, v1, v2, v3, v4, v5];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
		if (i === 5) v5 = v;
	}
</script>

<form>
	<select class="e" bind:value={v0}>
		<option value={v3}>t</option>
		<option value="b">t</option>
	</select>
	<select class="e" bind:value={v1}>
		<option value="a">t</option>
		<option value={v4} selected>t</option>
	</select>
	<select class="e" multiple bind:value={v2}>
		<option value={v5} selected>t</option>
		<option value="a">t</option>
	</select>
</form>
