<script module>
	let x = $state.raw({ n: 1 });
	export function set() {
		x.n = 2;
		x.n++;
		[x.n] = [3];
	}
	export { x };
</script>
