<script>
	let e = 'outer';
	let failing = Promise.reject(new Error('boom'));
</script>

{#await failing}
	<p>pending {e}</p>
{:catch e}
	<p>{e.message}</p>
{/await}

<p>{e}</p>
