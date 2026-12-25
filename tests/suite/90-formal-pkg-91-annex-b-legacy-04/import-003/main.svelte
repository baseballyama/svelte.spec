<script module>
	import { b } from './data.js';
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { a } from './data.js';
	let c = 8;
	function get0() {
		return c;
	}
	function run0() {
		b.m = b.m + 3;
	}
	$: console.log(0, c);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a.n)}</i>
<i>{s(1, b.n)}</i>
<i>{s(2, c)}</i>
<button on:click={() => { a.n = a.n + 3; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { c = c + 6; }}>x</button>
