<!-- svelte-ignore perf_avoid_inline_class --><style></style>
<script module>
	export function f() {
		return new (class {})();
	}
</script>
{f}
