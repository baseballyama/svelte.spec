<script>
	let array = $state(['A', 'B', 'C']);
</script>

<p>
{#each array as a}
	{a}<br/>
{/each}
</p>
<p>
	{#each ['space', ' ', 'between'] as word}
		{word}
	{/each}
</p>
<p id="spans">{#each array as c}<span>{c} </span>{/each}</p>
