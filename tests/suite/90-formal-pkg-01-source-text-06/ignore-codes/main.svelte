<!-- svelte-ignore state_referenced_locally -->
<script module>
	export function f() {
		return new (class {})();
	}
</script>
<!-- svelte-ignore perf_avoid_inline_class -->
<script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
