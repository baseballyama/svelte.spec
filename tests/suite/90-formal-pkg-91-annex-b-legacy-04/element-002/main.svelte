<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import B from './B.svelte';
	import U from './U.svelte';
	import { make } from './data.js';
	const data = make();
	let a = 1;
	let b = data.b;
	let c = 8;
	$: console.log(0, a);
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<svelte:element this={s(0, (a ? "b" : "u"))} class="e" />
<svelte:component this={s(1, (b.n ? B : U))} />
<i>{s(2, a)}</i>
<button on:click={() => { a = (a ? 0 : 1); }}>x</button>
<button on:click={() => { b.n = (b.n ? 0 : 1); }}>x</button>
<button on:click={() => { c = 47; }}>x</button>
