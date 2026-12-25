<script module>
	const s = $state({});
	({ a: s.a, b: [s.b = 1, ...s.c] } = { b: [] });
	s.a.b ??= 1;
	s[s.a]--;
	export { s };
</script>

<p>text</p>
