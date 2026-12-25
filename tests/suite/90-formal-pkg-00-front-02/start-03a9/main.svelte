<script>
	let xs = ['a', 'b'];
</script>

{#snippet Ω()}<b>s</b>{/snippet}{@render Ω()}{#each xs as x, Ω}<i>{x + Ω}</i>{/each}{#each xs as Ω}<u>{Ω}</u>{/each}
{#snippet Ω1()}<b>s</b>{/snippet}{@render Ω1()}{#each xs as x, Ω1}<i>{x + Ω1}</i>{/each}{#each xs as Ω1}<u>{Ω1}</u>{/each}
