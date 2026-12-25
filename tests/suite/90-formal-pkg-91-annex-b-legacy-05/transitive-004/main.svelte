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
	function pick(a, b) {
		return b;
	}
	$: list = pick(a, b);
	$: console.log(1, a[0].m);
	$: console.log(2, b[0].m);
	$: console.log(3, list[0].n);
</script>

{#each list as x}
	<button on:click={() => { x.m += 9; }}>x</button>
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].n)}</i>
<i>{s(b[0].n)}</i>
<i>{s(list[0].p.q)}</i>
