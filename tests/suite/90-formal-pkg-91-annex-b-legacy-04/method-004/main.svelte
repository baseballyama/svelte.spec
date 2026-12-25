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
	let a = data.a;
	let b = data.b;
	let c = 1;
	function get0() {
		return (b[1] ? a[0] : b[1]);
	}
	function run0() {
		a.push(36);
	}
	function run1() {
		b = b;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[1])}</i>
<i>{s(1, get0())}</i>
{#each b as x}
	<i>{s(2, x)}</i>
{/each}
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { b.push(60); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
