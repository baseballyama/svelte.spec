<script>
	let v0 = $state.raw("b");
	let v1 = $state.raw("b");
	let v2 = $state.raw("x");
	let v3 = $state.raw("q");

	export const get = () => [v0, v1, v2, v3];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
	}
</script>

<select class="e" bind:value={v0}>
		<option value="a" disabled>t</option>
		<option value="b">t</option>
		<option value={3}>t</option>
		<option value="b">t</option>
	</select>
<select class="e" bind:value={v1}>
		<option value="a" disabled>t</option>
		<optgroup disabled label="g"><option value="g">t</option></optgroup>
		<option value="b">t</option>
	</select>
<select class="e" bind:value={v2}>
		<option value="x" disabled>t</option>
		<option value="y" disabled>t</option>
	</select>
<select class="e" bind:value={v3}>
		
	</select>
