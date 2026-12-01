<script>
	let items = $state([{ a: '}', b: [1, 2, 3] }]);
</script>

<p>{#each items as { a, b: [c, ...d], e = "}]" }}{a}|{c}|{d.length}|{e}{/each}</p>
