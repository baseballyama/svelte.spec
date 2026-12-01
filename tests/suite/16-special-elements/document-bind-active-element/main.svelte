<script>
	let active = $state(null);
</script>

<svelte:document bind:activeElement={active} />
<input id="a" /><input id="b" />
<output>{active?.localName ?? 'none'}:{active?.id ?? ''}</output>
