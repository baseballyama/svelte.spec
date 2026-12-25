<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	var a = data.a;
	let b = data.b;
	const pick = (a, b) => b;
	$: console.log(0, a[0].items[0].items[0]);
	$: console.log(1, b[0].t);
</script>

{#each pick(a, b) as x0}
	{#each x0.items as x1}
		{#each x1.items as x2}
			<button on:click={() => { x2 = 28; }}>x</button>
			<i>{s(x2)}</i>
		{/each}
		<i>{s(x1.t)}</i>
	{/each}
	<i>{s(x0.t)}</i>
{/each}
<i>{s(a[0].items[0].items[0])}</i>
<i>{s(b[0].items[0].t)}</i>
