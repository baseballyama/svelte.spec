<script>
	let test = $state(42);
</script>

<div>
	{@debug test}
	<span>something {test}</span>
	<button onclick={() => test++}>inc</button>
</div>
