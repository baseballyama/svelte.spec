<script module>
	let x = $state({ n: 1 });
	export const set = () => {
		x += 2;
	};
	export { x as y };
</script>
