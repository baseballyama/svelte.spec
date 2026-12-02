<script>
	let items = $state(['a', 'a']);
</script>

<button onclick={() => items.push('a')}>add</button>
<p>{#each items as item}<span>{item}</span>{/each}</p>
<p>{#each items as item, i (i)}<span>{item}</span>{/each}</p>
<p>{#each items as item, i (item + i)}<span>{item}</span>{/each}</p>
