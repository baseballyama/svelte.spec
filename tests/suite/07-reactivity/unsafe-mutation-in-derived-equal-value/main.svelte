<script>
	// a component context makes the runes-mode check independent of legacy components loaded earlier (see the NOTE after state.unsafe-mutation.mode)
	$effect(() => {});
	let s = $state(1);
	let obj = $state({ a: 1 });
	function attempt(write) {
		try {
			write();
			return 'allowed';
		} catch {
			return 'refused';
		}
	}
	const result = $derived([
		attempt(() => (s = 1)),
		attempt(() => (obj.a = 1)),
		attempt(() => (s = 2)),
		attempt(() => (obj.a = 2))
	].join(' '));
</script>

<p>{result}</p>
<button onclick={() => console.log('values ' + s + ' ' + obj.a)}>read</button>
