<script>
	let callback;
	const thenable = {
		then(onfulfilled) {
			callback = onfulfilled;
		}
	};
</script>

<button onclick={() => callback('custom')}>resolve</button>
<output>{#await thenable}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>
