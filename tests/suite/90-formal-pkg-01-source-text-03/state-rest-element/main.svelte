<script module>
	let s = $state(1);
	export { s };
</script>

<script>
	const f = (v) => ([, ...s] = v);
</script>

<p>text</p>
