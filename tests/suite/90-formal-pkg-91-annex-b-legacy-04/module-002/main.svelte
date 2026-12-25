<script module>
	import { make as makeModule } from './data.js';
	const moduleData = makeModule();
	let m = 1;
	let k = moduleData.k;
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	let a = 2;
	function get0() {
		return (m ? k[1] : a);
	}
	function run0() {
		k.push(23);
	}
	function run1() {
		a = a + 9;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, m)}</i>
<i>{s(1, k[1])}</i>
<i>{s(2, get0())}</i>
<i>{s(3, m + a)}</i>
<button on:click={() => { m = 53; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
