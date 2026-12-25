<!-- c --><!-- svelte-ignore perf_avoid_inline_class --><script module>
	function f() {
		return new (class {})();
	}
	f;
</script>
<p>x</p>
<!-- c -->
<!-- svelte-ignore state_referenced_locally -->

<script>
	let s = $state(0);
	let a = s;
	class A {
		b = [s];
	}
	A;
</script>

{a}
