<script module>
	let s = $state(1);
	export { s };
</script>

<input bind:value={s} />
