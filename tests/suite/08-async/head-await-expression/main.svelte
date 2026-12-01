<script>
	let n = $state(1);
	const resolvers = [];

	function get(value) {
		if (value === 't1') return value;
		return new Promise((f) => resolvers.push(() => f(value)));
	}
</script>

<svelte:head>
	<title>{await get('t' + n)}</title>
</svelte:head>

<button onclick={() => n++}>+</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>
<p>{n}</p>
