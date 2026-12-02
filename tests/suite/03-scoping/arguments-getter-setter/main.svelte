<script>
	const o = {
		get a() {
			return arguments.length;
		},
		set a(v) {
			console.log(arguments.length);
		}
	};
	class C {
		m() {
			return arguments.length;
		}
	}
</script>

<p>{o.a} {new C().m(1, 2)}</p>
