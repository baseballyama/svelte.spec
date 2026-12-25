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
	let a = 3;
	let b = data.b;
	const alias = data.alias;
	let h = data.h;
	function get0(x) {
		return x.m + (b.m ? b.n : h.v.m);
	}
	function get1() {
		return a;
	}
	function get2(x) {
		return x.m + p.n;
	}
	function run0() {
		b.m = 53;
	}
	function run1() {
		alias.m = alias.m + 7;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<i>{@html s(0, get0(p))}</i>
<i>{@html s(1, get1())}</i>
<i>{@html s(2, get2(b))}</i>
<i>{s(3, (b.n ? p.m : h.v.n))}</i>
<i>{s(4, p.m)}</i>
<button on:click={() => { a = 39; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
<button on:click={() => { run1(); }}>x</button>
