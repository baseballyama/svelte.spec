<script>
	let name = 'world';
</script>

{let x = 0}
<button on:click={() => { x++; }}>b</button>
<p>{x}</p>
