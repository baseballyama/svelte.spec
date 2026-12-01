<script>
	let tag = $state('p');
</script>

<button onclick={() => (tag = 'span')}>switch</button>
<svelte:element this={tag} class="x">x</svelte:element>

<style>
	.x { color: red; }
	p { font-weight: bold; }
</style>
