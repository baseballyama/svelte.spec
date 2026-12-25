<script module>
	import { make as makeModule } from './data.js';
	const moduleData = makeModule();
	let m = 5;
	let k = moduleData.k;
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	let a = 3;
	function get0() {
		return (k.m ? k.m : k.m);
	}
	function run0() {
		m = m + 1;
	}
	function run1() {
		a = a + 3;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, m)}</i>
<i>{s(1, k.m)}</i>
<i>{s(2, get0())}</i>
<i>{s(3, m + a)}</i>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { k.m = 19; }}>x</button>
<button on:click={() => { run1(); }}>x</button>
