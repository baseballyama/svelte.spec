<script module>
	let x = $state({ n: 1 });
	export function set(x) {
		x = 2;
		x++;
	}
	export { x as y };
</script>
