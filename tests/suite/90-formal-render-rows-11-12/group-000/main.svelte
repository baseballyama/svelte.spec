<script>
	const vals = ["x","y","z"];
	let v = $state(["y"]);
	globalThis.__set = (x) => (v = x);
	globalThis.__get = () => (v === undefined ? "<undefined>" : $state.snapshot(v));
</script>

{#each vals as g}<input type="checkbox" value={g} bind:group={v} />{/each}
