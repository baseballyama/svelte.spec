<script>
	import { make } from './data.js';
	import Child from './Child.svelte';
	const data = make();
	let a = data.a;
	const s = (x) => x;
</script>

<Child {a} />
<b>{s(a[0].p.q)}</b>
<u on:click={() => { a = a; }}>r</u>
