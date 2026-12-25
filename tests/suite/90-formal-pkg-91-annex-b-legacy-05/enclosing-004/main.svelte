<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	const b = data.b;
	$: list = b;
	$: console.log(1, a[0].items[0]);
	$: console.log(2, b[0].items[0]);
	$: console.log(3, list[0].t);
</script>

{#each list as x0}
	{#each x0.items as x1}
		<button on:click={() => { x1 += 6; }}>x</button>
		<i>{s(x1)}</i>
	{/each}
	<i>{s(x0.items[0])}</i>
	<button on:click={() => { x0.items[0] = 23; }}>x</button>
{/each}
<i>{s(a[0].t)}</i>
<i>{s(b[0].t)}</i>
<i>{s(list[0].t)}</i>
