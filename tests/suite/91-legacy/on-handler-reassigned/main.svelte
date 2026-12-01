<script>
	let handler = () => console.log('a');
</script>

<button on:click={handler}>x</button>
<button on:click={() => (handler = () => console.log('b'))}>swap</button>
