<script>
	const things = [{ ok: true }, { ok: false }];
</script>

{#each things as thing}
	<input type="checkbox" bind:checked={thing.ok} />
{/each}
<div>
	{#each things as other}
		<span>{other.ok ? '+' : '-'}</span>
	{/each}
</div>
