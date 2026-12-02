<script>
	let numbers = $state([
		{ a: 3, b: 4, children: [{ a: 5, b: 6 }, { a: 7, b: 8 }] },
		{ a: 9, b: 10, children: [{ a: 11, b: 12 }] }
	]);
</script>

{#each numbers as { a, b, children }}
	{@const ab = a + b}
	<b>{ab}</b>
	{#each children as { a, b }}
		{@const ab = a + b}
		<u>{ab}</u>
	{/each}
	<i>{ab}</i>
{/each}
<button onclick={() => (numbers[0].children[0].a = 100)}>x</button>
