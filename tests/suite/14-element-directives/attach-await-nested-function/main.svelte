<script>
	const p = Promise.resolve(1);
</script>

<div {@attach (node) => { (async () => { node.title = String(await p); })(); }}></div>
