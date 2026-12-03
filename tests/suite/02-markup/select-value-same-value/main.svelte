<script>
	const raw = { id: 1 };
	const other = { id: 1 };
	let state = $state({ v: raw });
</script>

<select value={NaN}><option value={1}>a</option><option value={NaN}>b</option></select>
<select value={-0}><option value={0}>a</option><option value={-0}>b</option></select>
<select value={state.v}><option value={other}>a</option><option value={raw}>b</option></select>
