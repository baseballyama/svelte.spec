<script>
	let items = $state(['a', 'b']);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<output>{#each items as item, i (i)}<span>{item}</span>{/each}</output>
