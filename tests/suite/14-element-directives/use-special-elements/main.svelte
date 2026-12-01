<script>
	function a(node, label) {
		console.log(label, node === window, node === document, node === document.body);
		return { destroy: () => console.log('destroy', label) };
	}
</script>

<svelte:window use:a={'window'} />
<svelte:document use:a={'document'} />
<svelte:body use:a={'body'} />
<p>x</p>
