<script>
	const vals = ["x","y","z"];
	let v = $state([]);
	globalThis.__set = (x) => (v = x);
	globalThis.__get = () => (v === undefined ? "<undefined>" : $state.snapshot(v));
</script>

<select multiple bind:value={v}>{#each vals as g}<option value={g}>{g}</option>{/each}</select>
