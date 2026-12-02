<script module>
	function foo() {
		const foo = $derived(42);
		return () => foo;
	}
</script>

<script>
	let value = $derived.by(() => {
		const value = $state(0);
		return value;
	});
</script>

<p>{foo()()} {value}</p>
