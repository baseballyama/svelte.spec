<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { a, b } from './data.js';
	let c = 5;
	function get0() {
		return b[1];
	}
	function run0() {
		a[0] = a[0] + 3;
	}
	function run1() {
		b[0] = 18;
	}
	function run2() {
		c = c + 3;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[0])}</i>
<i>{s(1, b[0])}</i>
<i>{s(2, c)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
<button on:click={() => { run2(); }}>x</button>
