<script>
	let obj = $state({ key: 1, value: 3 });
</script>

<button onclick={() => (obj.value = 5)}>mutate</button>
<button onclick={() => (obj = { key: 1, value: 7 })}>reassign</button>
<button onclick={() => (obj.key = 3)}>change key</button>
<p>{#key obj.key}<span>{obj.value}</span>{/key}</p>
