<script>
	const thenable = {
		then(_, reject) {
			reject('sync error');
		}
	};
</script>

<output>{#await thenable}<i>pending</i>{:then v}<b>{v}</b>{:catch e}<s>{e}</s>{/await}</output>
