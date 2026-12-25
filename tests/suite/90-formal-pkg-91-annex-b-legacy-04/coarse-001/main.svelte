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
	let a = 5;
	let b = data.b;
	const alias = data.alias;
	let h = data.h;
	const w = writable(8);
	$w;
	function list() {
		return b;
	}
	function get0(x) {
		return x.m + (b[1] ? b[0] : a);
	}
	function get1() {
		return ($w ? a : a);
	}
	function get2() {
		return (p.m ? a : p.n);
	}
	function get3() {
		return (p.m ? p.n : b[1]);
	}
	function run0() {
		$w = $w + 2;
	}
	function run1() {
		b.pop();
	}
	function run2() {
		alias.m = alias.m + 9;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<Show v={s(0, get0(p))} />
<i class="a" title={s(1, get1())}></i>
<i>{@html s(2, get2())}</i>
<i>{@html s(3, get3())}</i>
<i>{s(4, b[0])}</i>
<Show v={s(5, p.m)} />
<i>{s(6, $w)}</i>
<button on:click={() => { run0(); }}>x</button>
{#each list() as x}
	<i>{s(7, x)}</i>
{/each}
<button on:click={() => { a = 26; }}>x</button>
<button on:click={() => { run1(); }}>x</button>
<button on:click={() => { run2(); }}>x</button>
