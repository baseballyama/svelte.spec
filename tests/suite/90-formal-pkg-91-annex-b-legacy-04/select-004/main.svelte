<script module>
	function s(id, x) {
		console.log('text', id);
		return x;
	}
</script>

<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	import { make } from './data.js';
	const data = make();
	var opts = data.opts;
	let sel = data.sel;
	let other = data.other;
	var out = data.out;
	function get0(x) {
		return x.m + opts[1].m;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<select bind:value={sel}>
	{#each opts as o}
		<option value={o}>{s(0, o.n + other.m)}</option>
	{/each}
</select>
<i>{s(1, other.m)}</i>
<button on:click={() => { sel.m = sel.m + 3; }}>x</button>
<button on:click={() => { sel = sel; }}>x</button>
<i>{s(2, out.n)}</i>
<button on:click={() => { opts = opts; }}>x</button>
<button on:click={() => { other.n = 19; }}>x</button>
<button on:click={() => { out = out; }}>x</button>
