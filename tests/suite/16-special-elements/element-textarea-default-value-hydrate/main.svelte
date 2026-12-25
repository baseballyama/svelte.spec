<script>
	const existing = typeof document === 'undefined' ? null : document.querySelector('textarea');
</script>

<svelte:element this="textarea" defaultValue="hello" {@attach (node) => console.log(node === existing)} />
