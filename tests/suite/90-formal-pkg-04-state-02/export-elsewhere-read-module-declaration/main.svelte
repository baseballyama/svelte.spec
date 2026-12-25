<script module>
	export let x = $state({ n: 1 });
</script>

<script>
	console.log(() => x);
</script>

{x.n}
