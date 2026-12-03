<script>
	let a = $state([]);
	a['01'] = 1;
	a[' 1 '] = 1;
	a['1e1'] = 1;
	a[''] = 1;
	let b = $state([]);
	b[2] = 1;
</script>

<output>{a.length} {b.length}</output>
