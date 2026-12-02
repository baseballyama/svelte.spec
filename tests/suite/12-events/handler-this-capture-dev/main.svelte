<script>
	function log(name) {
		return function (...args) {
			console.log(name, this.nodeName, args.length, args[0].type);
		};
	}
	const capture = log('capture');
	const delegated = log('delegated');
	const direct = log('direct');
	const el = log('svelte:element');
</script>

<div onclickcapture={capture}>
	<button onclick={delegated}>a</button>
	<p onping={direct}></p>
</div>
<svelte:element this="section" onping={el}></svelte:element>
