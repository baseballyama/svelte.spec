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
		return (a ? p.n : a);
	}
	function get1(x) {
		return x.m + (p.m ? p.m : a);
	}
	function get2() {
		return b.m;
	}
	function run0() {
		alias.n = alias.n + 1;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{s(0, get0())}</i>
<i>{s(1, get1(p))}</i>
<Show v={s(2, get2())} />
<Show v={s(3, (h.v.m ? p.m : b.n))} />
<i>{s(4, p.n)}</i>
<button on:click={() => { a = 55; }}>x</button>
<button on:click={() => { b.m = b.m + 6; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
