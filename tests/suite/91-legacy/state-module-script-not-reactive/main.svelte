<script context="module">
	let m = 0;
</script>

<script>
	let i = 0;
</script>

<button on:click={() => { m += 1; }}>m</button>
<button on:click={() => { i += 1; }}>i</button>
<p>{m} {i}</p>
