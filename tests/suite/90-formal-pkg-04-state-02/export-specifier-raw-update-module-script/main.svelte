<script module>
	let x = $state.raw({ n: 1 });
	export function set() {
		x++;
	}
	export { x };
</script>
