<script>
	let count = $state(0);
	let get = () => 'first ' + count;
	let d = $derived(get());
	get = () => 'second ' + count;
</script>

<button onclick={() => count++}>{d}</button>
