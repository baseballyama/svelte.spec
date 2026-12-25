<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { make } from './data.js';
	const data = make();
	const a = data.a;
	const b = data.b;
	let c = 2;
	function get0(x) {
		return x.n + (c ? c : a.p.q);
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a.n)}</i>
<i>{s(1, b.m)}</i>
<i>{s(2, (b.m ? b.n : b.n))}</i>
<button on:click={() => { a.n = a.n + 8; }}>x</button>
<button on:click={() => { b.m = b.m + 6; }}>x</button>
<button on:click={() => { c = 53; }}>x</button>
