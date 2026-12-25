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
	let b = 8;
	let c = data.c;
	let d = 1;
	function get0() {
		return a[1];
	}
	function get1(x) {
		return x.p.q + d;
	}
	function run0() {
		a[1] = 35;
	}
	function run1() {
		b = 42;
	}
	$: console.log(0, c.n);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0())}</i>
<i>{s(1, c.p.q)}</i>
<i>{s(2, d)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
<button on:click={() => { c = c; }}>x</button>
