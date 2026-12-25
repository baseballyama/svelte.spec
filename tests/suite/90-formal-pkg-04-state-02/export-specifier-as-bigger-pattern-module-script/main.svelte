<script module>
	let x = $state({ n: 1 });
	export function set() {
		let o = {};
		[{ a: [o.x, ...[x]] }, o.y] = [{ a: [1, 2] }, 3];
	}
	export { x as y };
</script>
