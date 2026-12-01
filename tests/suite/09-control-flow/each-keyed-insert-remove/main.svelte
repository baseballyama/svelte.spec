<script>
	let items = $state(['a', 'b', 'c']);
</script>

<button onclick={() => items.splice(1, 0, 'x')}>insert</button>
<button onclick={() => items.splice(0, 1)}>remove first</button>
<button onclick={() => (items = ['y', ...items.filter((i) => i !== 'b'), 'z'])}>mixed</button>
<output>{#each items as item (item)}<span>{item}</span>{/each}</output>
