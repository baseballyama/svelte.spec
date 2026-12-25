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
	let a = 9;
	let b = data.b;
	let c = 7;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<svelte:element this={s(0, (a ? "b" : "u"))} class="e" />
<svelte:component this={s(1, (b.m ? B : U))} />
<i>{s(2, a)}</i>
<button on:click={() => { a = (a ? 0 : 1); }}>x</button>
<button on:click={() => { b.m = (b.m ? 0 : 1); }}>x</button>
<button on:click={() => { c = c + 8; }}>x</button>
