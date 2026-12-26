<!-- svelte-ignore perf_avoid_inline_class --><style></style><script module>
	export function f() {
		return new (class {})();
	}
</script>
<!-- svelte-ignore state_referenced_locally -->
<p>x</p><!-- svelte-ignore state_referenced_locally --><script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
