<script module>
	import { p } from './data.svelte.js';
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { writable } from 'svelte/store';
	import Show from './Show.svelte';
	import { make } from './data.svelte.js';
	const data = make();
	var a = 9;
	let b = data.b;
	const alias = data.alias;
	let h = data.h;
	export let q;
	const w = writable(data.$w);
	$w;
	function list() {
		return b;
	}
	function get0() {
		return (a ? p.m : a);
	}
	function get1() {
		return a;
	}
	function get2() {
		return (p.m ? p.n : p.m);
	}
	function get3(x) {
		return x.v.m + (b[0] ? p.m : h.v.m);
	}
	function run0() {
		alias.m = alias.m + 4;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0())}</i>
<Show v={s(1, get1())} />
<i>{s(2, get2())}</i>
<i class="a" title={s(3, get3(h))}></i>
<i class="a" title={s(4, h.v.n)}></i>
<i>{s(5, p.n)}</i>
<i>{s(6, $w.m)}</i>
<button on:click={() => { $w.n = 26; }}>x</button>
{#each list() as x}
	<i>{s(7, x)}</i>
{/each}
<button on:click={() => { a = a + 4; }}>x</button>
<button on:click={() => { b.push(32); }}>x</button>
<button on:click={() => { run0(); }}>x</button>
