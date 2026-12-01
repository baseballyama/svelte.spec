<script>
	let n = $state(1);
	let d = $derived(n * 2);
</script>

<button onclick={() => { n = 7; console.log(d); }}>go</button>
<output>{d}</output>
