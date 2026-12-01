<script>
	let C = $state(0);
	const c = class C {
		static who() {
			return typeof C;
		}
	};
</script>

<button onclick={() => C++}>{c.who()} {C}</button>
