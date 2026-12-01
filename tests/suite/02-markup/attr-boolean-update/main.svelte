<script>
	let d = $state(true);
</script>

<button onclick={() => (d = !d)}>go</button>
<input disabled={d} />
