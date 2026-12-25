<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

<script>
	console.log(() => x);
</script>

{x.n}
