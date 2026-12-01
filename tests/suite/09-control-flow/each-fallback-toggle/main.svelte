<script>
	let items = $state([]);
</script>

<button onclick={() => items.push(items.length)}>add</button>
<button onclick={() => (items = [])}>clear</button>
<output>{#each items as item}<i>{item}</i>{:else}<b>empty</b>{/each}</output>
