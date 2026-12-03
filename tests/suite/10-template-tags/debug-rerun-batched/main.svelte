<script>
	let a = $state(1);
	let b = $state(1);
</script>

{@debug a, b}
<button onclick={() => { a++; a++; b++; }}>change</button>
