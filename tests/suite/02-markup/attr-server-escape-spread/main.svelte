<script>
	const unsafe = { toString: () => '"><script>alert(42)<\/script>' };
	let props = {
		foo: '"></div><script>alert(42)</' + 'script>',
		bar: "'></div><script>alert(42)</" + 'script>',
		qux: '&&&',
		quux: unsafe
	};
</script>

<div {...props}></div>
<div title={unsafe}></div>
