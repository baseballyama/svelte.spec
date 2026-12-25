<script>
	let xs = ['a', 'b'];
</script>

{#snippet _()}<b>s</b>{/snippet}{@render _()}{#each xs as x, _}<i>{x + _}</i>{/each}{#each xs as _}<u>{_}</u>{/each}{#each xs as _}<p {_}></p>{/each}
{#snippet _1()}<b>s</b>{/snippet}{@render _1()}{#each xs as x, _1}<i>{x + _1}</i>{/each}{#each xs as _1}<u>{_1}</u>{/each}{#each xs as _1}<p {_1}></p>{/each}
{#snippet __a()}<b>s</b>{/snippet}{@render __a()}{#each xs as x, __a}<i>{x + __a}</i>{/each}{#each xs as __a}<u>{__a}</u>{/each}{#each xs as __a}<p {__a}></p>{/each}
