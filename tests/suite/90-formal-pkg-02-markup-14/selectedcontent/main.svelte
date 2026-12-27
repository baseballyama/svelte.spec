<script>
	let v0 = $state.raw("own");
	let v1 = $state.raw("b");

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
	}
</script>

<select class="e" value={v1}>
	<selectedcontent>c {v0}</selectedcontent>
	<option value="a">A</option>
	<option value="b">B{v0}</option>
</select>
