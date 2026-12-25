<script>
	let [first, last] = $state('xy');
</script>

<button onclick={() => ([first, last] = 'ab')}>update</button>
<p>{first}.{last}</p>
