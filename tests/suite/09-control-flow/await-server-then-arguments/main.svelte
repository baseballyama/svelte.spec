<script>
	const calls = [];
	const thenable = {
		then(onFulfilled, onRejected) {
			calls.push(onFulfilled === null ? 'null' : typeof onFulfilled, typeof onRejected);
		}
	};
</script>

<p>{#await thenable}<i>pending</i>{/await}</p>
<p>{calls.join(',')}</p>
