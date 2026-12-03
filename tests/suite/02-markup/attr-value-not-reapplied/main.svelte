<script>
	let count = $state(0);
	let value = $state('');
	let checked = $state(false);
</script>

<input type="text" {value} data-count={count} />
<textarea {value} data-count={count}></textarea>
<input type="checkbox" {checked} data-count={count} />
<input type="text" {...{ value }} data-count={count} />
<input type="checkbox" {...{ checked }} data-count={count} />
<button onclick={() => count++}>{count}</button>
