<script>
	const thenable = {
		then(resolve) {
			resolve?.('ok');
		}
	};
</script>

<output>{#await thenable}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>
