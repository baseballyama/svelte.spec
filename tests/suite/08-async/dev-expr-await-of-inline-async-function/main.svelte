<script>
	let count = $state(1);
	let suffix = $state('a');

	async function identity(x) {
		return await x;
	}
</script>

<button onclick={() => count++}>count</button>
<button onclick={() => (suffix = 'b')}>suffix</button>
<p>{await identity(await count)}</p>
<p>{(await count, identity(count), suffix)}</p>
