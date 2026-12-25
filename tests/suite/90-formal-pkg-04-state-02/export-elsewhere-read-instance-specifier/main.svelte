<script>
	let x = $state({ n: 1 });
	console.log(() => x);
	export { x as y };
</script>

{x.n}
