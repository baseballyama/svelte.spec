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
	class C {
		static n = 9;
		static p = data.C.p;
	}
	let c = 4;
	function get0() {
		return C.p.q;
	}
	function run0() {
		c = 23;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, C.n)}</i>
<i>{s(1, get0())}</i>
<button on:click={() => { C.p.q = C.p.q + 2; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
