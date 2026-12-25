<script module>
	function s(x) {
		return x;
	}
</script>

<script>
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	const b = data.b;
	const pick = (a, b) => a;
	$: console.log(0, a[0]);
	$: console.log(1, b[0]);
</script>

{#each pick(a, b) as x}
	<input bind:value={x} />
	<i>{s(x)}</i>
{/each}
<i>{s(a[0])}</i>
<i>{s(b[0])}</i>
