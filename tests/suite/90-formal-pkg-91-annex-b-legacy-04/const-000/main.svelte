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
	let c = 9;
	function get0() {
		return b[1];
	}
	function run0() {
		b[0] = 60;
	}
	function run1() {
		c = c + 8;
	}
	$: console.log(0, a[0].n);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[0].m)}</i>
<i>{s(1, c)}</i>
<i>{s(2, b[0])}</i>
<button on:click={() => { a[0].m = 20; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
