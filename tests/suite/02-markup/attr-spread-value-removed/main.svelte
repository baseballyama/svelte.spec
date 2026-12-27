<script>
	let on = $state(true);
</script>

<button onclick={() => (on = false)}>remove</button><progress {...on ? { value: 3, max: 5 } : { max: 5 }}></progress><meter {...on ? { value: 3, max: 5 } : { max: 5 }}></meter><li {...on ? { value: 3 } : {}}>a</li><data {...on ? { value: 'x' } : {}}>b</data>
