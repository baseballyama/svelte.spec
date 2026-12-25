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
	var a = 6;
	var b = data.b;
	const alias = data.alias;
	let h = data.h;
	const w = writable(data.$w);
	$w;
	function list() {
		return b;
	}
	function get0() {
		return h.v.p.q;
	}
	function get1(x) {
		return x.m + (a ? $w.m : a);
	}
	function get2() {
		return (a ? p.p.q : p.n);
	}
	function get3() {
		return b[1];
	}
	function run0() {
		$w.m = 49;
	}
	function run1() {
		alias.n = 27;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i class="a" title={s(0, get0())}></i>
<i class="a" title={s(1, get1($w))}></i>
<i>{s(2, get2())}</i>
<Show v={s(3, get3())} />
<Show v={s(4, h.v.n + b[1])} />
<Show v={s(5, p.p.q)} />
<i>{@html s(6, $w.m)}</i>
<button on:click={() => { run0(); }}>x</button>
{#each list() as x}
	<i>{s(7, x)}</i>
{/each}
<button on:click={() => { a = 45; }}>x</button>
<button on:click={() => { b.push(50); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
