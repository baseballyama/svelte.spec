<script>
	let count = 0;
</script>

<div>
	<slot {count} />
	<slot name="foo" {count} />
	<slot name="bar" />
	<slot name="baz" thing={2} />
	<button on:click={() => (count += 1)}>+1</button>
</div>
