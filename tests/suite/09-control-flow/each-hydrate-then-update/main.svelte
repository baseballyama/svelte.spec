<script>
	let items = $state(['a', 'b']);
</script>

<button onclick={() => (items = ['b', 'c'])}>update</button>
<p>{#each items as item (item)}<i>{item}</i>{/each}</p>
<p>{#each items as item}<i>{item}</i>{:else}none{/each}</p>
