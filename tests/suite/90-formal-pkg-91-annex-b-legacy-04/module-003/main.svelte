<script module>
	import { make as makeModule } from './data.js';
	const moduleData = makeModule();
	let m = 3;
	let k = moduleData.k;
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	let a = 9;
	function get0() {
		return m;
	}
	function run0() {
		m = 15;
	}
	function run1() {
		k[1] = 14;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, m)}</i>
<i>{s(1, k[1])}</i>
<i>{s(2, a)}</i>
<i>{s(3, m + a)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
<button on:click={() => { a = a + 6; }}>x</button>
