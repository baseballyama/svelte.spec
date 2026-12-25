<script module>
	let s = $state(1);
	export { s };
</script>

<p bind:this={s}>text</p>
