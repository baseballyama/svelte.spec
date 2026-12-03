<script>
	let v = $state(true);
</script>

<input type="checkbox" indeterminate={v} />
<button onclick={() => (v = !v)}>go</button>
