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
	let a = 8;
	let b = data.b;
	let c = data.c;
	let d = 5;
	function get0(x) {
		return x.p.q + a;
	}
	function get1(x) {
		return x.p.q + b.n;
	}
	function run0() {
		a = a + 1;
	}
	function run1() {
		d = d + 5;
	}
	$: console.log(0, d);
	$: sum = d;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0(b))}</i>
<i>{s(1, get1(b))}</i>
<i>{s(2, get0(b))}</i>
<i>{s(3, sum)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { b.n = b.n + 7; }}>x</button>
<button on:click={() => { run1(); }}>x</button>
