<script>
	let v0 = $state.raw("a");
	let v1 = $state.raw("a");
	let v2 = $state.raw("x");
	let v3 = $state.raw(["a"]);
	let v4 = $state.raw(["a"]);
	let v5 = $state.raw("a");
	let v6 = $state.raw("b");
	let v7 = $state.raw("c");

	export const get = () => [v0, v1, v2, v3, v4, v5, v6, v7];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
		if (i === 4) v4 = v;
		if (i === 5) v5 = v;
		if (i === 6) v6 = v;
		if (i === 7) v7 = v;
	}
</script>

<form>
	<select class="e" bind:value={v0} defaultValue={v6}>
		<option value="a">t</option>
		<option value="b">t</option>
		<option value="c">t</option>
	</select>
	<select class="e" bind:value={v1}>
		<option value="d" disabled>t</option>
		<optgroup disabled label="g"><option value="g">t</option></optgroup>
		<option value="b">t</option>
		<option value="a">t</option>
	</select>
	<select class="e" bind:value={v2}>
		<option value="x" disabled>t</option>
	</select>
	<select class="e" multiple bind:value={v3}>
		<option value="b" selected>t</option>
		<option value="a">t</option>
		<option selected>c</option>
	</select>
	<select class="e" multiple bind:value={v4}>
		<option value="a">t</option>
	</select>
</form>
<form>
	<select class="e" bind:value={v5} defaultValue="b">
		<option value="a">t</option>
		<option value="b">t</option>
	</select>
	<select class="e" bind:value={v7}>
		<option value="a" selected>t</option>
		<option value="b" selected>t</option>
		<option value="c">t</option>
	</select>
</form>
