<script>
	let items = $state(['x']);
</script>

{#snippet as()}<span>as</span>{/snippet}{#snippet async()}<span>async</span>{/snippet}{#snippet from()}<span>from</span>{/snippet}{#snippet get()}<span>get</span>{/snippet}{#snippet of()}<span>of</span>{/snippet}{#snippet set()}<span>set</span>{/snippet}{@render as()}{@render async()}{@render from()}{@render get()}{@render of()}{@render set()}{#each items as item, undefined}<i>{undefined}</i>{/each}{#each items as item, NaN}<i>{NaN}</i>{/each}{#each items as item, Infinity}<i>{Infinity}</i>{/each}
