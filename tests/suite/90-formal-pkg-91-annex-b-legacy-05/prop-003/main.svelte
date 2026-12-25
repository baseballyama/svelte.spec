<script>
	import { make } from './data.js';
	import Child from './Child.svelte';
	const data = make();
	let a = data.a;
	let b = data.b;
	const s = (x) => x;
</script>

<Child {a} {b} />
<b>{s(a[0].p.q) + ',' + s(b[0].n)}</b>
<u on:click={() => { a = a; b = b; }}>r</u>
