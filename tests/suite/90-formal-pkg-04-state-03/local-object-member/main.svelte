<script>
	let v = $state({ a: 1 });
	v.a = 2;
	v.a++;
	[v.a] = [3];
	v.b = v.a;
</script>
