<script>
	const list = $state(['a', 'b']);
</script>

<button onclick={() => (list.length = 0)}>clear</button>
<button onclick={() => list.push('z')}>push</button>
{#each list as item}<p>{item}</p>{/each}
<span>{list.length}</span>
