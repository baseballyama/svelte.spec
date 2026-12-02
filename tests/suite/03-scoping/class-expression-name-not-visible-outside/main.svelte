<script>
	const c = class Inner {
		static self() {
			return Inner === c;
		}
	};
</script>

<p>{c.self()} {typeof Inner}</p>
