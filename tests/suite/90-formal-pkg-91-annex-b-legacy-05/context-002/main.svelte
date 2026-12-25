<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
</script>

{#each a as x}
	{#each x.items as y}
		{#each y.items as z}
			<input bind:value={z.m} />
			<i>{s(z.m)}</i>
		{/each}
		<i>{s(y.items[0].n)}</i>
	{/each}
	<i>{s(x.items[0].items[0].n)}</i>
{/each}
<i>{s(a[0].t)}</i>
