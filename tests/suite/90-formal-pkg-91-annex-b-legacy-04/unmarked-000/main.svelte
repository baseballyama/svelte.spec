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
	let a = 9;
	var b = data.b;
	const alias = data.alias;
	let h = data.h;
	function get0() {
		return (a ? h.v.n : a);
	}
	function get1() {
		return p.n;
	}
	function get2() {
		return (b.n ? b.m : h.v.n);
	}
	function run0() {
		alias.n = alias.n + 6;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i class="a" title={s(0, get0())}></i>
<i>{@html s(1, get1())}</i>
<i>{s(2, get2())}</i>
<i>{s(3, a)}</i>
<i>{s(4, p.n)}</i>
<button on:click={() => { a = a + 7; }}>x</button>
<button on:click={() => { b.n = b.n + 3; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
