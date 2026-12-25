<script>
	let a = [{ items: [{ n: 1 }] }];
	$: console.log(a[0].items[0].n);
</script>

{#each a as a}{#each a.items as x}<button on:click={() => x.n++}>{x.n}</button>{/each}{/each}
<button on:click={() => (a = a)}>r</button>
