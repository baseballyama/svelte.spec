<script>
	export var x = $state({ n: 1 });
</script>

<input bind:value={() => 1, (v) => (x = v)} />
