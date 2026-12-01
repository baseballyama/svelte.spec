<script>
	let a = $state(true);
	let b = $state(true);

	function check(name, value) {
		console.log(name);
		return value;
	}
</script>

<button onclick={() => (a = !a)}>a</button>
<button onclick={() => (b = !b)}>b</button>
<output>{#if check('a', a)}A{:else if check('b', b)}B{:else}C{/if}</output>
