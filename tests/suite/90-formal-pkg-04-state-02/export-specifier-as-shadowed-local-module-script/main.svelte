<script module>
	let x = $state({ n: 1 });
	export function set() {
		let x = 1;
		{
			x = 2;
		}
		[x] = [3];
	}
	export { x as y };
</script>
