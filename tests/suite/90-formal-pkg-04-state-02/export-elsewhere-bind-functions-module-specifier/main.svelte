<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

<input bind:value={() => 1, (v) => (x = v)} />
