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
	var c = 5;
	function get0(x) {
		return x.n + b.n;
	}
	function run0() {
		a[0].m = a[0].m + 4;
	}
	$: console.log(0, a[0].m);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[1].m + a[0].m)}</i>
<i>{s(1, get0(b))}</i>
<i>{s(2, b.n)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { b.m = b.m + 8; }}>x</button>
<button on:click={() => { c = c + 1; }}>x</button>
