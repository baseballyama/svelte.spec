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
	$: console.log(0, a[0]);
	$: console.log(1, b[0]);
</script>

{#each b as x}
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0])}</i>
<i>{s(b[0])}</i>
