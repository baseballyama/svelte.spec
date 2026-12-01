<script>
	let p = $state(Promise.resolve({ a: 1, b: 2 }));
</script>

{#await p then { a, b: a }}
	{a}
{/await}
