<script>
	const c = class $C {
		static who() {
			return typeof $C;
		}
	};
</script>

<p>{c.who()}</p>
