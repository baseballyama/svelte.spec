<script>
	let c = $state(true);
</script>

<button onclick={() => (c = !c)}>go</button>
<input type="checkbox" checked={c} />
