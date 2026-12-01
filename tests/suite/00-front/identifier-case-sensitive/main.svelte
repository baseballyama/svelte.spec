<script>
	let items = $state(['x']);
</script>

{#each items as item, If}<span>{If}</span>{/each}{#each items as item, NULL}<span>{NULL}</span>{/each}{#snippet True()}<span>T</span>{/snippet}{@render True()}
