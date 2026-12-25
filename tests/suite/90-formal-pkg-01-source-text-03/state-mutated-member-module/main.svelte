<script module>
	const s = $state({});
	s.a = 1;
	s.b++;
	delete s.a;
	[s.a] = [2];
	export { s };
</script>

<p>text</p>
