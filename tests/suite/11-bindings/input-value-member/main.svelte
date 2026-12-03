<script>
	let form = $state({ user: { name: 'a' } });
	let list = $state(['x', 'y']);
	let index = $state(1);
</script>

<input bind:value={form.user.name} />
<input bind:value={list[index]} />
<button onclick={() => (index = 0)}>first</button>
<output>{form.user.name} {list.join(',')}</output>
