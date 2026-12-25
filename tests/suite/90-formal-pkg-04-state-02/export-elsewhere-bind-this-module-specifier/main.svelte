<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

<p bind:this={x}></p>
