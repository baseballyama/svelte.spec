<!-- svelte-ignore perf_avoid_inline_class -->{@html 1}<script module>
	export function f() {
		return new (class {})();
	}
</script>
<!-- svelte-ignore state_referenced_locally --><svelte:boundary>x</svelte:boundary><script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
