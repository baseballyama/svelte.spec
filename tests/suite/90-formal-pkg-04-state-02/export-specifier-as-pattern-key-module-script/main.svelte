<script module>
	let x = $state({ n: 1 });
	export function set() {
		let y;
		({ x: y, [x.n]: y } = { x: 1 });
	}
	export { x as y };
</script>
