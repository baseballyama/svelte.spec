<script>
	const vals = ["x","y","z"];
	let v = $state();
	globalThis.__set = (x) => (v = x);
	globalThis.__get = () => (v === undefined ? "<undefined>" : $state.snapshot(v));
</script>

<select multiple bind:value={v}><option value="x" selected>x</option><option value="y" selected>y</option><option value="z">z</option></select>
