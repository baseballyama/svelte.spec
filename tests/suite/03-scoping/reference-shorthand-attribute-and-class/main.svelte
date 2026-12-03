<script>
	let title = $state('outer');
	let active = $state(false);
</script>

<button onclick={() => (title = 'changed')}>change</button>
<p {title} class:active>outer</p>
{#each [{ title: 'inner', active: true }] as { title, active }}
	<p {title} class:active>inner</p>
{/each}
