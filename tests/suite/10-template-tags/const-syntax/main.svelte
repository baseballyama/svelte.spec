<script>
	let items = $state([{ a: 1, b: [2] }]);
</script>

{#each items as item}
	{@const x = item.a}
	{@const { a, b: [c] } = item}
	{@const [first] = item.b}
	{@const seq = (item.a, item.b)}
	{x}{a}{c}{first}{seq}
{/each}
