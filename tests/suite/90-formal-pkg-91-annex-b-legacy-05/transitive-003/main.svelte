<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	let a = data.a;
	let b = data.b;
	$: list = a;
	$: console.log(1, a[0].p.q);
	$: console.log(2, b[0].p.q);
	$: console.log(3, list[0].p.q);
</script>

{#each list as x}
	<button on:click={() => { x.n = 40; }}>x</button>
	<i>{s(x.p.q)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(b[0].m)}</i>
<i>{s(list[0].m)}</i>
