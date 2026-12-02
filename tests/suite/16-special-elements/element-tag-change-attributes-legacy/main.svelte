<script>
	let tag = 'div';
	let clicks = 0;
</script>

<svelte:element this={tag} style="color: red;" on:click={() => clicks++}>Foo</svelte:element>
<button on:click={() => (tag = 'h1')}>h1</button>
<output>{clicks}</output>
