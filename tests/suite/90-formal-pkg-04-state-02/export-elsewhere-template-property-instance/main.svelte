<script>
	export var x = $state({ n: 1 });
</script>

<button onclick={() => x.n++}>{x.n}</button>
