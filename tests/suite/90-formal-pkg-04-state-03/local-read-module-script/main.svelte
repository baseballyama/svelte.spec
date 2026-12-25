<script module>
	let v = $state(0);
	console.log(v);
	class A {
		x = v;
		static y = v;
		[v] = 1;
		static {
			console.log(v);
		}
	}
</script>
