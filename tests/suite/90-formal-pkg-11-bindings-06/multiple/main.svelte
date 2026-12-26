<script>
	// the objects that the test also uses
	export const objects = { o2: { id: 2 } };
	let v0 = $state.raw(["c", "a", "none"]);
	let v1 = $state.raw(1);

	export const get = () => [v0, v1];
	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" multiple bind:value={v0}>
		<option value="a">t</option>
		<option value={1}>t</option>
		<option value={objects.o2}>o</option>
		<optgroup disabled label="g"><option value="c">t</option></optgroup>
		<option value="a">t</option>
		<option>c</option>
	</select>
