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
	var c = 9;
	function get0(x) {
		return x.n + c;
	}
	function run0() {
		b.m = b.m + 7;
	}
	function run1() {
		c = 29;
	}
	$: console.log(0, c);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[0].m)}</i>
<i>{s(1, (a[0].n ? b.m : b.n))}</i>
<i>{s(2, b.n)}</i>
<button on:click={() => { a[0].m = a[0].m + 3; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
