<script>
	let tag = $state('p');
	let color = $state('red');
</script>

<button onclick={() => (color = 'blue')}>color</button>
<svelte:element this={tag} style:color style:left|important="1px" />
