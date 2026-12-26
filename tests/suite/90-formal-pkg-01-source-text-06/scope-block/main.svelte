<!-- svelte-ignore perf_avoid_inline_class -->{#if true}x{/if}<script module>
	export function f() {
		return new (class {})();
	}
</script>
<!-- svelte-ignore state_referenced_locally -->{#key 1}x{/key}<script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
