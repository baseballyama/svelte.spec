<script module>
	const shared = $state({ n: 0 });
</script>

<script>
	export let a = 1;
</script>

<p>{a}{shared.n}</p>
