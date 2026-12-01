<script>
	const plain = { text: 'a' };
	const reactive = $state({ text: 'b' });
</script>

<input bind:value={plain.text} />
<input bind:value={reactive.text} />
