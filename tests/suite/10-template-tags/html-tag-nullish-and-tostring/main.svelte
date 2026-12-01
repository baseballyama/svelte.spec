<script>
	const obj = { toString: () => '<em>o</em>' };
</script>

<p>[{@html undefined}][{@html null}][{@html 42}][{@html obj}][{@html false}]</p>
