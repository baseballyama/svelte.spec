<script module>
	function f() {
		return new (class {})();
	}
	f;
</script>
<!-- svelte-ignore state_referenced_locally, perf_avoid_inline_class, a11y_missing_attribute -->
<script>
	let s = $state(0);
	let a = s;
	class A {
		b = [s];
	}
	A;
</script>
<img><img>
{a}
