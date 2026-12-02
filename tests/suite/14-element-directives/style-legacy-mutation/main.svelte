<svelte:options runes={false} />

<script>
	let settings = { fontSize: 12, bg: 'green' };
	let modify = false;
	$: if (modify) {
		settings.fontSize = 50;
	}
</script>

<button on:click={() => (modify = true)}>modify</button>
<p style:font-size="{settings.fontSize}px" style="background-color: {settings.bg}"></p>
