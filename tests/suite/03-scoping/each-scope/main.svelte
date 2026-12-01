<script>
	let a = ['x', 'y'];
	let empty = [];
</script>

<ul>
	{#each a as a (a)}
		<li>{a}</li>
	{/each}
</ul>

{#each empty as empty}
	<p>item</p>
{:else}
	<p>{Array.isArray(empty)}</p>
{/each}
