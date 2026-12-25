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
		<button on:click={() => { y.m += 9; }}>x</button>
		<i>{s(y.p.q)}</i>
	{/each}
	<i>{s(x.items[0].m)}</i>
{/each}
<i>{s(a[0].t)}</i>
