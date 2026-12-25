<script module>
	export let x = $state({ n: 1 });
</script>

<button onclick={() => ([x] = [2])}>x</button>
