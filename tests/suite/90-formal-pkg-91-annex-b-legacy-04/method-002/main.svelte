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
	let c = 9;
	function get0() {
		return (a[0] ? a[0] : b[1]);
	}
	function run0() {
		b.push(14);
	}
	function run1() {
		a[1] = a[1] + 3;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[0])}</i>
<i>{s(1, get0())}</i>
{#each b as x}
	<i>{s(2, x)}</i>
{/each}
<button on:click={() => { a.fill(38); }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
