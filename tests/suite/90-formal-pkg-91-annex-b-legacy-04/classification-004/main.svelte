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
	let c = 8;
	let d = 4;
	function get0() {
		return a;
	}
	function get1() {
		return b.m;
	}
	$: console.log(0, c);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0())}</i>
<i>{s(1, d)}</i>
<i>{s(2, c)}</i>
<button on:click={() => { a = a + 1; }}>x</button>
<button on:click={() => { b = b; }}>x</button>
<button on:click={() => { c = c + 3; }}>x</button>
