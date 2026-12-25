<script>
	let request = $state(0);
	let outer = $state(true);
	let items = $state(['a', 'b']);
	let value = $state(0);

	$effect(() => {
		if (request > 0) items = ['b'];
	});
	$effect(() => {
		if (request > 0) outer = false;
	});
	$effect(() => {
		if (request > 0) items = ['a', 'b'];
	});
	$effect(() => {
		if (request > 0) {
			outer = true;
			value = request;
		}
	});
</script>

<button onclick={() => request++}>toggle</button>
<button onclick={() => value++}>value</button>

<output>{#if outer}<b>{#each items as item (item)}{item}{value}{/each}</b>{/if}</output>
