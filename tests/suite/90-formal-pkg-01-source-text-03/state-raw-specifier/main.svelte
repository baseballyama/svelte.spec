<script module>
	let s = $state.raw(1);
	export { s as t };
</script>

<script>
	const f = () => (s = 2);
</script>

<p>text</p>
