<script>
	const vals = ["x","y","z"];
	let v = $state("init");
	globalThis.__set = (x) => (v = x);
	globalThis.__get = () => (v === undefined ? "<undefined>" : $state.snapshot(v));
</script>

<div contenteditable="true" bind:textContent={v}></div>
