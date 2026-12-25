<script module>
	let x = $state({ n: 1 });
	export function set() {
		[x = 1] = [2];
	}
	export { x as y };
</script>
