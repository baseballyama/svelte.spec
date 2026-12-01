<script>
	let count = $state(1);
	const input = $state({ a: 1 });

	function capture(value) {
		return () => value;
	}

	function live(object) {
		return () => object.a;
	}

	function lazy(get) {
		return () => get();
	}

	const captured = capture(count);
	const fromProxy = live(input);
	const fromGetter = lazy(() => count);
	const accessor = {
		get value() {
			return count * 10;
		}
	};
</script>

<button onclick={() => {
	count += 1;
	input.a += 1;
}}>{captured()} {fromProxy()} {fromGetter()} {accessor.value}</button>
