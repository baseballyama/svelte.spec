<script>
	const id = $props.id();
	let x;
	export const f = () => ([x, { y: id }] = [1, { y: 'x' }]);
</script>
