<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { a, b } from './data.js';
	var c = 9;
	function get0() {
		return b[1];
	}
	function run0() {
		c = 43;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[1])}</i>
<i>{s(1, b[0])}</i>
<i>{s(2, get0())}</i>
<button on:click={() => { a[1] = a[1] + 2; }}>x</button>
<button on:click={() => { b[0] = b[0] + 8; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
