<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
</script>

{#each a as x}
	{#each x.items as y}
		<button on:click={() => { y.n += 2; }}>x</button>
		<i>{s(y.p.q)}</i>
	{/each}
	<i>{s(x.items[0].m)}</i>
{/each}
<i>{s(a[0].items[0].p.q)}</i>
