<script>
	let items = $state(['x']);
</script>

{#each items as item, inx}<span>{inx}</span>{/each}{#each items as item, iffy}<span>{iffy}</span>{/each}{#each items as item, classes}<span>{classes}</span>{/each}{#each items as item, instanceofx}<span>{instanceofx}</span>{/each}{#snippet newer()}<span>n</span>{/snippet}{@render newer()}{#snippet thisOne()}<span>t</span>{/snippet}{@render thisOne()}
