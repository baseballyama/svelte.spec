<script>
	let array = $state([1, 2]);
	let baz = $state(3);
	const foo = (item) => item;
</script>

{#each array as item}
	<p>{foo(item)}</p>
	{@const bar = array.map((item) => {
		const bar = baz;
		const foo = (item) => item * bar;
		return foo(item);
	})}
	<p>{bar}</p>
{/each}
<button onclick={() => (baz = 5)}>x</button>
