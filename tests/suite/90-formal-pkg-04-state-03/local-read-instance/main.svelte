<script>
	let v = $state(0);
	console.log(v);
	let s0 = $state([v]);
	let { d = v } = {};
	if (v) {
		console.log(`${v}`);
	}
	class A {
		x = v;
		static y = v;
		[v] = 1;
		static {
			console.log(v);
		}
	}
	console.log({ v }, v.x, typeof v);
	[v] = [1];
	for (v of [1]) console.log(1);
	v = v + 1;
	v.x = 1;
	function f(x = v) {
		console.log(x);
	}
</script>
