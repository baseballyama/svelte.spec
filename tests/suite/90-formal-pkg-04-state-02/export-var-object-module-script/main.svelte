<script module>
	export var x = $state({ n: 1 });
	export function set() {
		({ a: { b: x } } = { a: { b: 2 } });
	}
</script>
