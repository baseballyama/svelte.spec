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
	let a = 5;
	function get0() {
		return (a ? k[0] : k[1]);
	}
	function run0() {
		a = 48;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, m)}</i>
<i>{s(1, k[0])}</i>
<i>{s(2, a)}</i>
<i>{s(3, m + a)}</i>
<button on:click={() => { m = m + 9; }}>x</button>
<button on:click={() => { k.fill(54); }}>x</button>
<button on:click={() => { run0(); }}>x</button>
