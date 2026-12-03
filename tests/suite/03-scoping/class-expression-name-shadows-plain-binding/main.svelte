<script>
	let C = 1;
	const c = class C {
		static self() {
			return C === c;
		}
	};
</script>

<p>{c.self()} {C}</p>
