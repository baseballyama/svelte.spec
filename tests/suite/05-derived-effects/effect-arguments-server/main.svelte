<script>
	function make(name) {
		console.log(name);
		return () => {};
	}
	$effect(make('effect'));
	$effect.pre(make('pre'));
	$effect.root(make('root-stmt'));
	const stop = $effect.root(make('root-expr'));
	const value = stop();
</script>

<p>{typeof stop} {value}</p>
