<!-- svelte-ignore perf_avoid_inline_class --><!-- c --><script module>
	export function f() {
		return new (class {})();
	}
</script>
<!-- svelte-ignore state_referenced_locally -->
<!-- svelte-ignore a11y_hidden -->
<script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
