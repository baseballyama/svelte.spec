<script>
	let v0 = $state.raw("x");
	let v1 = $state.raw("d");
	let v2 = $state.raw(null);

	export function set(i, v) {
		if (i === 0) v0 = v;
		if (i === 1) v1 = v;
		if (i === 2) v2 = v;
	}
</script>

<form>
<textarea class="e">

st</textarea>
<textarea class="e">a{v0}</textarea>
<textarea class="e" value={v0}></textarea>
<textarea class="e" defaultValue={v1}></textarea>
<textarea class="e" value={v0} defaultValue={v1}></textarea>
<textarea class="e" value={v2} defaultValue={v1}></textarea>
</form>
