<script module>
	let { x } = $state({ x: 1 });
	export function set() {
		x = 2;
	}
	export { x as y };
</script>
