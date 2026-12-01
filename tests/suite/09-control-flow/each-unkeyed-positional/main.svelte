<script>
	let items = $state(['a', 'b', 'c']);
</script>

<button onclick={() => items.reverse()}>reverse</button>
<button onclick={() => items.shift()}>shift</button>
<button onclick={() => items.push('z')}>push</button>
<output>{#each items as item, i}<span>{i}:{item}</span>{/each}</output>
