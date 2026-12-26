<!-- svelte-ignore perf_avoid_inline_class -->x<script module>
	export function f() {
		return new (class {})();
	}
</script>
<!-- svelte-ignore state_referenced_locally -->&#x200b;<script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
