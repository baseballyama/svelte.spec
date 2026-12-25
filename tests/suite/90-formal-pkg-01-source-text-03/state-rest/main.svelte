<script module>
	let s = $state(1);
	export { s };
</script>

<script>
	const f = (v) => ({ a: { b: s = 1 } } = v);
</script>

<p>text</p>
