<script>
	let name = $state('xy');
	let [first, last] = $derived(name);
</script>

<button onclick={() => (name = 'abc')}>update</button>
<p>{first}.{last}</p>
