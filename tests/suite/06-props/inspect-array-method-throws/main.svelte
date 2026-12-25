<script>
	let list = $state([3, 1, 2]);
	let count = $state(0);

	$inspect(count).with((type, value) => console.log(type, value));

	function failing() {
		try {
			list.sort(() => {
				throw new Error('boom');
			});
		} catch {}
	}
</script>

<button onclick={failing}>sort</button>
<button onclick={() => count++}>increment</button>
