<script>
	const a = [1];
	const b = [2];
</script>

{#each (a) as x}<p>{x}</p>{/each}
{#each (a).concat(b)}<b>x</b>{/each}
{#each a.length > 1 || (b), i}<i>{i}</i>{/each}
