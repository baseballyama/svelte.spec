<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

<svelte:window bind:scrollY={x} />
