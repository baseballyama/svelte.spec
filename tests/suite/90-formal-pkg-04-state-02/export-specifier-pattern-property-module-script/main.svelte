<script module>
	let { x } = $state({ x: 1 });
	export function set() {
		x.n = 2;
		x.n++;
		[x.n] = [3];
	}
	export { x as y };
</script>
