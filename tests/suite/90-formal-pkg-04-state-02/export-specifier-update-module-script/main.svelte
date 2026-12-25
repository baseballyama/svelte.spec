<script module>
	let x = $state({ n: 1 });
	export function set() {
		x++;
	}
	export { x };
</script>
