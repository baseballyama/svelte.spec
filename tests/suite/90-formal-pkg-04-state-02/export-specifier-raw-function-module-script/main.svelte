<script module>
	let x = $state.raw({ n: 1 });
	export function set() {
		x = 2;
	}
	export { x };
</script>
