<script>
	let d = $state(false);
</script>

<button onclick={() => (d = true)}>go</button>
<input type="checkbox" checked defaultChecked={d} />
