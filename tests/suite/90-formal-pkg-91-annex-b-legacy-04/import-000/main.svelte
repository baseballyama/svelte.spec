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
	let c = 6;
	function get0(x) {
		return x.n + a.p.q;
	}
	function run0() {
		b.n = b.n + 4;
	}
	$: console.log(0, c);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a.n)}</i>
<i>{s(1, b.n)}</i>
<i>{s(2, get0(a))}</i>
<button on:click={() => { a.n = 38; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { c = c + 5; }}>x</button>
