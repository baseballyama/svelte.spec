<script>
	// the objects that the test also uses
	export const objects = { o1: { id: 1 } };
	let v0 = $state(objects.o1);
	let v1 = $state(objects.o1);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" value={v0}>
	<option value="a">t</option>
	<option value={v1}>t</option>
</select>
