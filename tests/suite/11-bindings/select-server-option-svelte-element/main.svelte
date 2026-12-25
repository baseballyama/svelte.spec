<script>
	let v = $state('b');
	let tag = $state('option');
</script>

<select bind:value={v}><option>a</option><svelte:element this={tag} value="b">B</svelte:element></select>
