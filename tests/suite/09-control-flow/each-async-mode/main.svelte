<script>
	let items = $state(['a', 'b']);
</script>

<button onclick={() => items.unshift('z')}>unshift</button>
<p>{#each items as item, i (item)}<span>{i}{item}</span>{/each}</p>
<p>{#each await Promise.resolve(items.slice()) as item}<i>{item}</i>{:else}none{/each}</p>
