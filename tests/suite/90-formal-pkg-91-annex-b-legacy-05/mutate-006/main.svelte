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
	const pick = (a, b) => b;
	$: console.log(0, a[0].p.q);
	$: console.log(1, b[0].m);
</script>

{#each pick(a, b) as x}
	<button on:click={() => { x.m += 3; }}>x</button>
	<i>{s(x.m)}</i>
{/each}
<i>{s(a[0].m)}</i>
<i>{s(b[0].p.q)}</i>
