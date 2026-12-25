<script module>
	import { p } from './data.svelte.js';
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import Show from './Show.svelte';
	import { make } from './data.svelte.js';
	const data = make();
	let a = 5;
	let b = data.b;
	const alias = data.alias;
	let h = data.h;
	function get0() {
		return h.v.n;
	}
	function get1() {
		return (a ? a : p.n);
	}
	function get2() {
		return (b.n ? p.n : p.m);
	}
	function run0() {
		alias.m = alias.m + 7;
	}
	$: console.log(0, b.n);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{@html s(0, get0())}</i>
<i>{@html s(1, get1())}</i>
<Show v={s(2, get2())} />
<i>{@html s(3, p.n)}</i>
<i>{s(4, p.n)}</i>
<button on:click={() => { a = 35; }}>x</button>
<button on:click={() => { b.n = 23; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
