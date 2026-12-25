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
	let list;
	$: list = a;
	$: console.log(1, a[0].m);
	$: console.log(2, b[0].m);
	$: console.log(3, list[0].m);
</script>

{#each list as x}
	<button on:click={() => { x.p.q = 40; }}>x</button>
	<i>{s(x.n)}</i>
{/each}
<i>{s(a[0].p.q)}</i>
<i>{s(b[0].n)}</i>
<i>{s(list[0].n)}</i>
