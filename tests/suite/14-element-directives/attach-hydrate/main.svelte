<script>
	const existing = typeof document !== 'undefined' ? document.querySelector('main p') : null;
</script>

<p {@attach (node) => console.log('same node', node === existing)}>server</p>
