<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let b = $state(initial(2));
</script>

<section>{#each [n] as x}{@const { a } = { a: b }}{@const [b] = [x]}<p>{a}{b}</p>{/each}</section>
