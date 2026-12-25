<script module>
	let x = $state({ n: 1 });
	export function set() {
		if (true) {
			x ??= 2;
		}
	}
	export { x as y };
</script>
