<script>
	let xs = ['a', 'b'];
</script>

{#snippet inx()}<b>s</b>{/snippet}{@render inx()}{#each xs as x, inx}<i>{x + inx}</i>{/each}{#each xs as inx}<u>{inx}</u>{/each}{#each xs as inx}<p {inx}></p>{/each}
{#snippet iffy()}<b>s</b>{/snippet}{@render iffy()}{#each xs as x, iffy}<i>{x + iffy}</i>{/each}{#each xs as iffy}<u>{iffy}</u>{/each}{#each xs as iffy}<p {iffy}></p>{/each}
{#snippet classes()}<b>s</b>{/snippet}{@render classes()}{#each xs as x, classes}<i>{x + classes}</i>{/each}{#each xs as classes}<u>{classes}</u>{/each}{#each xs as classes}<p {classes}></p>{/each}
