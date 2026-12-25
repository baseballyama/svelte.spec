<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { make, p } from './data.svelte.js';
	const data = make();
	let a = 7;
	var b = data.b;
	const alias = data.alias;
	let h = data.h;
	function list() {
		return b;
	}
	function get0(x) {
		return x.v.n + (h.v.p.q ? b[0] : p.n);
	}
	function get1() {
		return p.p.q;
	}
	function get2(x) {
		return x.v.p.q + p.p.q;
	}
	function run0() {
		alias.n = alias.n + 3;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{@html s(0, get0(h))}</i>
<i>{@html s(1, get1())}</i>
<i>{s(2, get2(h))}</i>
<i>{@html s(3, b[0])}</i>
<i>{@html s(4, p.p.q)}</i>
{#each list() as x}
	<i>{s(5, x)}</i>
{/each}
<button on:click={() => { a = a + 4; }}>x</button>
<button on:click={() => { b[1] = b[1] + 7; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { p.p.q = 28; }}>x</button>
