<script module>
	let x = $state({ n: 1 });
	export function set() {
		({ a: { b: x } } = { a: { b: 2 } });
	}
	export { x as y };
</script>
