<script>
	let xs = ['a', 'b'];
</script>

{#snippet 𝑥()}<b>s</b>{/snippet}{@render 𝑥()}{#each xs as x, 𝑥}<i>{x + 𝑥}</i>{/each}{#each xs as 𝑥}<u>{𝑥}</u>{/each}
{#snippet 𝑥a()}<b>s</b>{/snippet}{@render 𝑥a()}{#each xs as x, 𝑥a}<i>{x + 𝑥a}</i>{/each}{#each xs as 𝑥a}<u>{𝑥a}</u>{/each}
