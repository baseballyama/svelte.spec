<script>
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#await p catch e}<button onclick={() => ({ a: { e } } = { a: { e: 1 } })}>a</button>{/await}
