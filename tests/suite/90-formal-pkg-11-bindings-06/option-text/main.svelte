<script>
	let v0 = $state.raw("x 1");
	let v1 = $state.raw("x  1");
	let v2 = $state.raw("x 1");
	let v3 = $state.raw(1);
	let v4 = $state.raw(["3 3"]);
	let v5 = $state.raw(3);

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

<select class="e" bind:value={v0}>
		<option>plain</option>
		<option>x {v3}</option>
		<option>{v3}</option>
		<option>{v1}</option>
		<option></option>
		<option value="v">t</option>
	</select>
<select class="e" multiple bind:value={v4}>
		<option>{v5} {v5}</option>
		<option>{v5}</option>
		<option>{" "}a{"\t "}b </option>
	</select>
