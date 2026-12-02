<script>
	let count = $state(0);
</script>

<button onclick={async () => { await Promise.resolve(); count += 1; }}>{count}</button>
<p>{(async () => await Promise.resolve(1))() && 'x'}</p>
