<script>
	let get = $state(Promise.resolve(() => "a"));
</script>

<input bind:value={await get, (v) => {}} />
