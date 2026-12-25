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
		return m;
	}
	function run0() {
		a = a + 8;
	}
	$: console.log(0, m);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, m)}</i>
<i>{s(1, k.n)}</i>
<i>{s(2, get0())}</i>
<i>{s(3, m + a)}</i>
<button on:click={() => { m = m + 9; }}>x</button>
<button on:click={() => { k.m = 18; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
