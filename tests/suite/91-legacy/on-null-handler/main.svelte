<script>
	let handler = null;
</script>

<button on:click={handler}>x</button>
<button on:click={() => (handler = () => console.log('set'))}>set</button>
