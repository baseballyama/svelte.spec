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
	let b = 6;
	let c = 3;
	var d = data.d;
	function get0() {
		return a[1];
	}
	function get1() {
		return a[0];
	}
	function run0() {
		a.push(27);
	}
	function run1() {
		b = b + 8;
	}
	$: console.log(0, c);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0())}</i>
<i>{s(1, d.n)}</i>
<i>{s(2, c)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
<button on:click={() => { c = 47; }}>x</button>
