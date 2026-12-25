<script module>
	export var { a: [x], ...r } = $state({ a: [1] });
	export function set() {
		x = 2;
	}
</script>
