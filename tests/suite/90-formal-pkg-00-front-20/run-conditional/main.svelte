<script>
	let a = 0;
	let b = 'x';
	let c = 'y';
</script>

<button on:click={() => (a = a ? 0 : 1)}>a</button>
<button on:click={() => (b += 'b')}>b</button>
<button on:click={() => (c += 'c')}>c</button>
<p>{a ? b : c}</p>
