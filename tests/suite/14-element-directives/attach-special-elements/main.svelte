<script>
	const att = (label) => (node) => console.log(label, node === window, node === document, node === document.body);
</script>

<svelte:window {@attach att('window')} />
<svelte:document {@attach att('document')} />
<svelte:body {@attach att('body')} />
<p>x</p>
