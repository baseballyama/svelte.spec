<script>
	import { make } from './data.js';
	import Child from './Child.svelte';
	const data = make();
	let a = data.a;
	let b = data.b;
	const s = (x) => x;
</script>

<Child {a} {b} />
<b>{s(a[0].n) + ',' + s(b[0].p.q)}</b>
<u on:click={() => { a = a; b = b; }}>r</u>
