<script>
	const p = $state({ a: 1 });
</script>

<button onclick={() => console?.log(p)}>1</button>
<button onclick={() => console.log?.(p)}>2</button>
