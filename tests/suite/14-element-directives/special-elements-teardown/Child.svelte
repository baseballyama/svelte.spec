<script>
	let { n } = $props();
	function kind(node) {
		return node === window ? 'window' : node === document ? 'document' : node === document.body ? 'body' : 'other';
	}
	function a(node) {
		console.log('action', kind(node));
		return { destroy: () => console.log('destroy', kind(node)) };
	}
	function att(node) {
		console.log('attach', kind(node), n);
		return () => console.log('cleanup', kind(node));
	}
</script>

<svelte:window use:a {@attach att} />
<svelte:document use:a {@attach att} />
<svelte:body use:a {@attach att} />
<p>{n}</p>
