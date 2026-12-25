<script>
	export var x = $state({ n: 1 });
</script>

<svelte:window bind:scrollY={x} />
