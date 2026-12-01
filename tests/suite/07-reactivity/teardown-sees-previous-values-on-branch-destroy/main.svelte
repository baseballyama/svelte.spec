<script>
	let user = $state({ name: 'a' });
</script>

{#if user}
	{(() => {
		$effect(() => {
			const name = user.name;
			return () => console.log('teardown ' + (user === null ? 'null' : user.name));
		});
		return '';
	})()}
	<p>{user.name}</p>
{/if}
<button onclick={() => (user = null)}>clear</button>
