<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	$: console.log(0, a[0].items[0]);
</script>

{#each a as x0}
	{#each x0.items as x1}
		<button on:click={() => { x1 += 3; }}>x</button>
		<i>{s(x1)}</i>
	{/each}
	<i>{s(x0.items[0])}</i>
	<button on:click={() => { x0.t += 5; }}>x</button>
{/each}
<button on:click={() => { a[0].t += 3; }}>x</button>
<i>{s(a[0].t)}</i>
