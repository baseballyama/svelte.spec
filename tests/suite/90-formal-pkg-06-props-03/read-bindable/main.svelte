<script>
	let { v = $bindable(1) } = $props();
	const c = [v];
	console.log(v);
	if (c) {
		console.log(v.x);
	}
	class C {
		x = v;
		static {
			console.log(v);
		}
	}
	console.log(C);
</script>
