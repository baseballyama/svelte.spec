<script>
	let numbers = [{ a: 3, b: 4, children: [{ a: 5, b: 6 }] }];
	let foos = [{ nums: [1, 2] }];
	const foo = (item) => item;
	const func = 100;
	let baz = 3;
</script>

<button on:click={() => (baz = 4)}>change</button>
{#each numbers as { a, b, children }, index}
	{@const ab = a + b}
	<b>{ab}</b>
	{#each children as { a, b }}
		{@const ab = a + b}
		<u>{ab}</u>
	{/each}
	<i>{ab}</i>
	{@const mapped = [1, 2].map((a) => {
		const foo = (item) => item * baz;
		function inner(foos, num) {
			return [...foos.map((foo) => foo), num];
		}
		return inner(foos[index].nums, foo(a)).join('/');
	})}
	<p>{foo(a)} {mapped.join(' ')}</p>
	{@const [func_1] = [[12, 13]]}
	<s>{(() => JSON.stringify(func_1))()} {func}</s>
{/each}
