<script>
	let show = $state(false);
	const thenable = {
		then(_, reject) {
			reject('sync error');
		}
	};
</script>

<button onclick={() => (show = true)}>show</button>
{#if show}<output>{#await thenable}<i>pending</i>{:then v}<b>{v}</b>{:catch e}<s>{e}</s>{/await}</output>{/if}
