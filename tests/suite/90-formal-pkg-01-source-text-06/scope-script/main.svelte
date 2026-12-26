<!-- svelte-ignore state_referenced_locally, perf_avoid_inline_class --><script module>
	export function f() {
		return new (class {})();
	}
</script><script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
