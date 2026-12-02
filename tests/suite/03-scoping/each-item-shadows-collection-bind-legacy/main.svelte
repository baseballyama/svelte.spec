<script>
	let a = ['Hello'];
	let x = ['k'];
	let data = { k: 'K' };
</script>

{#each a as a}
	{a}
	<input bind:value={a} />
{/each}
{#each x as x}
	<input bind:value={data[x]} />
{/each}
<p>{data.k}</p>
