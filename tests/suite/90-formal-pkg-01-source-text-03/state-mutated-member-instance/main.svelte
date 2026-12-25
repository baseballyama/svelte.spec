<script>
	export const s = $state({});
	s.a = 1;
	s.b++;
	delete s.a;
	[s.a] = [2];
</script>

<p>text</p>
