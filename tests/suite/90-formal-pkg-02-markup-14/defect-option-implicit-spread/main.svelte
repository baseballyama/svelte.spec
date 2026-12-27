<script>
	let v0 = $state.raw(2);

	export function set(i, v) {
		if (i === 0) v0 = v;
	}
</script>

<select class="e" value={v0}>
	<option {...{ title: 'x' }}>{1}</option>
	<option {...{ title: 'x' }}>{2}</option>
</select>
<select class="e" multiple value={[1]}>
	<option {...{ title: 'x' }}>{1}</option>
	<option {...{ title: 'x' }}>b</option>
</select>
