<svelte:options runes />

<script>
	const o = $state({});
	let value = $state('');
	function use(object) {
		object.used = true;
	}
</script>

<input bind:value={() => value, (v) => use((o.x = {}))} />
