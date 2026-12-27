<script>
	const f = Object.assign(() => 1, { toJSON: () => ({ a: 0 }) });

	class A {
		toJSON() {
			return { a: 1 };
		}
	}
</script>

<p>{$state.snapshot(f) === f} {JSON.stringify($state.snapshot(new A()))}</p>
