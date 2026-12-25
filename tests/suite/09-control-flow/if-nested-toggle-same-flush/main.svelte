<script>
	let request = $state(0);
	let outer = $state(true);
	let inner = $state(true);
	let value = $state(0);

	$effect(() => {
		if (request > 0) inner = false;
	});
	$effect(() => {
		if (request > 0) outer = false;
	});
	$effect(() => {
		if (request > 0) inner = true;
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

<output>{#if outer}<b>{#if inner}{value}{/if}</b>{/if}</output>
