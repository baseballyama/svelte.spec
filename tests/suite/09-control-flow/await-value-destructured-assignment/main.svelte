<script>
	let p = $state(Promise.resolve({ a: 1 }));
</script>

{#await p then { a }}<button onclick={() => (a = 2)}>{a}</button>{/await}
