<script module>
	let s = $state(1);
	const f = (v) => {
		[s] = v;
	};
	export { s };
</script>

<p>text</p>
