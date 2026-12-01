<script>
	const plain = { text: 'a' };
</script>

<!-- svelte-ignore binding_property_non_reactive -->
<input bind:value={plain.text} />
<input bind:value={() => plain.text, (v) => (plain.text = v)} />
