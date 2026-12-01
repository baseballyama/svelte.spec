<script>
	function early() {
		return foo;
	}

	console.log(typeof foo, foo, early());
	var foo = $state(10);
	console.log(foo, early());

	function wrap(initial) {
		var value = $state(initial);
		return {
			get: () => value,
			set: (v) => (value = v)
		};
	}

	const wrapped = wrap(0);
	console.log(wrapped.get());
	wrapped.set(1);
	console.log(wrapped.get());
</script>

<button onclick={() => foo++}>{foo}</button>
<p>{early()}</p>
