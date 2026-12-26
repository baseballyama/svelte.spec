<script module>
	console.log('module');
	let created = 0;
	let total = $state(0);
</script>

<script>
	created++;
	const id = 'child ' + created;
	let own = $state(0);
	const report = () => id + ' own ' + own + ' total ' + total + ' created ' + created;
	console.log(report());
</script>

<div>
	{let inner = $state(0)}
	<button onclick={() => { own++; total++; console.log(report()); }}>{id} {own} {total}</button>
	<button onclick={() => inner++}>{inner}</button>
	{#each ['a', 'b'] as x}
		{let item = $state(0)}
		<button onclick={() => item++}>{x} {item}</button>
	{/each}
</div>
