<script>
	let items = $state(['x']);
</script>

{#each items as item, $i}<span>{$i}</span>{/each}{#each items as item, _i}<span>{_i}</span>{/each}{#each items as item, ñ}<span>{ñ}</span>{/each}{#each items as item, 名前}<span>{名前}</span>{/each}{#snippet Ωmega()}<span>s</span>{/snippet}{@render Ωmega()}
