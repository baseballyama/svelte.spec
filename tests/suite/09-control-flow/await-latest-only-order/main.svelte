<script>
	const resolvers = [];
	function make() {
		return new Promise((r) => resolvers.push(r));
	}
	let promise = $state(make());
</script>

<button onclick={() => (promise = make())}>new</button>
<button onclick={() => resolvers[1]('second')}>second</button>
<button onclick={() => resolvers[0]('first')}>first</button>
<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>
