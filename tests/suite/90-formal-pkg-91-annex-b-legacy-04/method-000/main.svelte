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
	const a = data.a;
	let b = data.b;
	let c = 9;
	function get0() {
		return a[0];
	}
	function run0() {
		b.pop();
	}
	function run1() {
		b = b;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, a[0])}</i>
<i>{s(1, b[0])}</i>
{#each b as x}
	<i>{s(2, x)}</i>
{/each}
<button on:click={() => { a.fill(36); }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
