<script>
	function action(node, fn) {}
</script>

<div use:action={async () => await Promise.resolve(1)}></div>
<div {@attach async (node) => {
	await Promise.resolve();
}}></div>
