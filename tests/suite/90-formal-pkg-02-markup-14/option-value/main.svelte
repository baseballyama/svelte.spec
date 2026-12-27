<script>
	// the objects that the test also uses
	export const objects = { o1: { id: 1 } };
	let v0 = $state.raw(1);
	let v1 = $state.raw("w");
	let v2 = $state.raw(3);
	let v3 = $state.raw([1, objects.o1, null, "x"]);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
		if (i === 3) v3 = v;
	}
</script>

<select class="e" value={v0}>
	<option value="1">one</option>
	<option value={1}>t</option>
	<option value={true}>t</option>
	<option value={null}>t</option>
	<option value={undefined}>t</option>
	<option value={objects.o1}>t</option>
	<option>{2}</option>
	<option>{objects.o1}</option>
	<option>x</option>
	<option value={1}>t</option>
	<option value={v1}>w</option>
	<option>{v2}</option>
</select>
<select class="e" multiple value={v3}>
	<option value="1">one</option>
	<option value={1}>t</option>
	<option value={true}>t</option>
	<option value={null}>t</option>
	<option value={undefined}>t</option>
	<option value={objects.o1}>t</option>
	<option>{2}</option>
	<option>{objects.o1}</option>
	<option>x</option>
	<option value={1}>t</option>
	<option value={v1}>w</option>
	<option>{v2}</option>
</select>
