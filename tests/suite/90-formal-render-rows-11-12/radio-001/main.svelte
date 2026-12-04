<script>
	const vals = ["x","y","z"];
	let v = $state("z");
	globalThis.__set = (x) => (v = x);
	globalThis.__get = () => (v === undefined ? "<undefined>" : $state.snapshot(v));
</script>

{#each vals as g}<input type="radio" name="r" value={g} bind:group={v} />{/each}
