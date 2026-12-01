<script>
	let v = $state('a');
</script>

<button onclick={() => (v = null)}>go</button>
<input value={v} /><input value="s" />
