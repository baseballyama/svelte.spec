<script module>
	function foo() {
		const foo = $derived(42);
		return () => foo;
	}
</script>

<script>
	let value = $derived.by(() => {
		const value = $state(1);
		return value;
	});
	let result = 'correct';
	let flag = $derived(false);
	label: if (flag) result = 'wrong';
</script>

<p>{foo()()} {value} {result}</p>
