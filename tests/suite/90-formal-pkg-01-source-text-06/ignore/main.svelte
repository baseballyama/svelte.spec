<!-- svelte-ignore perf_avoid_inline_class --><script module>
	export function f() {
		return new (class {})();
	}
</script>
<p>x</p>
<!-- svelte-ignore perf_avoid_inline_class, state_referenced_locally -->

<script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
