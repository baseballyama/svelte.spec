<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { a, b } from './data.js';
	var c = 3;
	function get0(x) {
		return x.n + (b.m ? a.n : c);
	}
	function run0() {
		b.n = b.n + 1;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a.m)}</i>
<i>{s(1, b.m)}</i>
<i>{s(2, get0(a))}</i>
<button on:click={() => { a.m = a.m + 7; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { c = c + 4; }}>x</button>
