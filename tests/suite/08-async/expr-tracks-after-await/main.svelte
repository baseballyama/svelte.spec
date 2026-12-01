<script>
	let a = $state(1);
	let b = $state(10);
</script>

<button onclick={() => b++}>b</button>

<p>{(await Promise.resolve(a)) + b}</p>
