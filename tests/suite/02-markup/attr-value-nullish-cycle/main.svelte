<script>
	let value = $state();
</script>

<input type="text" {value} />
<button onclick={() => (value = 'foo')}>s</button>
<button onclick={() => (value = null)}>n</button>
<button onclick={() => (value = undefined)}>u</button>
