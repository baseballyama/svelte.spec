<script>
	let xs = ['a', 'b'];
</script>

{#each xs as x, $a}<i>{x + $a}</i>{/each}
{#each xs as x, $1}<i>{x + $1}</i>{/each}
