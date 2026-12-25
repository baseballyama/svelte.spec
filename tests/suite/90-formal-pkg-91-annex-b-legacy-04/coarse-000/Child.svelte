<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { writable } from 'svelte/store';
	import Show from './Show.svelte';
	import { make, p } from './data.svelte.js';
	const data = make();
	let a = 9;
	let b = data.b;
	const alias = data.alias;
	let h = data.h;
	export let q;
	const w = writable(4);
	$w;
	function get0() {
		return a;
	}
	function get1() {
		return (a ? a : a);
	}
	function get2() {
		return a;
	}
	function get3(x) {
		return x.p.q + h.v.n;
	}
	function run0() {
		alias.p.q = alias.p.q + 2;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0())}</i>
<i>{s(1, get1())}</i>
<i class="a" title={s(2, get2())}></i>
<Show v={s(3, get3(p))} />
<i>{@html s(4, $w)}</i>
<i>{s(5, p.n)}</i>
<i>{@html s(6, $w)}</i>
<button on:click={() => { $w = $w + 4; }}>x</button>
<button on:click={() => { a = a + 5; }}>x</button>
<button on:click={() => { b.n = b.n + 2; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { p.p.q = p.p.q + 3; }}>x</button>
