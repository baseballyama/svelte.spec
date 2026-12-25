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
	let a = data.a;
	let b = data.b;
	let c = data.c;
	let d = data.d;
	function get0() {
		return (a[0] ? a[1] : b[0]);
	}
	function get1(x) {
		return x.p.q + (d.m ? d.n : d.m);
	}
	function run0() {
		a.pop();
	}
	$: console.log(0, c.n);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0())}</i>
<i>{s(1, d.m)}</i>
<i>{s(2, c.p.q)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { b[1] = b[1] + 4; }}>x</button>
<button on:click={() => { c.n = c.n + 1; }}>x</button>
