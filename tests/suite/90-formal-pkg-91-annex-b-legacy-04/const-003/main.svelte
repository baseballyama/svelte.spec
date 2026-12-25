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
	let c = 7;
	function get0(x) {
		return x.n + a.n;
	}
	function run0() {
		a.n = 16;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a.n)}</i>
<i>{s(1, c)}</i>
<i>{s(2, b.m)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { b.n = 58; }}>x</button>
<button on:click={() => { c = c + 9; }}>x</button>
