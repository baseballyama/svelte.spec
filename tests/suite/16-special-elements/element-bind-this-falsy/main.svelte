<script>
	let tag = $state('p');
	let el = $state();
</script>

<svelte:element this={tag} bind:this={el}>x</svelte:element>
<button onclick={() => (tag = null)}>remove</button>
<output>{el === null ? 'null' : el?.localName}</output>
