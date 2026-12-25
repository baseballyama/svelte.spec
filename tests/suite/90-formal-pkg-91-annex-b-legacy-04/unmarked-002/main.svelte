<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import Show from './Show.svelte';
	import { make, p } from './data.svelte.js';
	const data = make();
	let a = 2;
	let b = data.b;
	const alias = data.alias;
	let h = data.h;
	function get0() {
		return a;
	}
	function get1(x) {
		return x.n + (p.n ? p.m : a);
	}
	function get2() {
		return b.m;
	}
	function run0() {
		alias.m = alias.m + 7;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<Show v={s(0, get0())} />
<i class="a" title={s(1, get1(p))}></i>
<i>{s(2, get2())}</i>
<Show v={s(3, p.n)} />
<Show v={s(4, p.m)} />
<button on:click={() => { a = 31; }}>x</button>
<button on:click={() => { b.n = b.n + 5; }}>x</button>
<button on:click={() => { run0(); }}>x</button>
