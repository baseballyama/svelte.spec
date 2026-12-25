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
	let rows = data.rows;
	let other = data.other;
	let out = data.out;
	function get0() {
		return (other.m ? other.n : other.n);
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

{#each rows as row}
	<select bind:value={row.sel}>
		{#each opts as o}
			<option value={o}>{s(0, o.m + other.n)}</option>
		{/each}
	</select>
	<i>{s(1, other.m + other.m)}</i>
	<button on:click={() => { row.sel.n = row.sel.n + 1; }}>x</button>
{/each}
<button on:click={() => { rows = rows; }}>x</button>
<i>{s(2, out.n)}</i>
<button on:click={() => { opts = opts; }}>x</button>
<button on:click={() => { other = other; }}>x</button>
<button on:click={() => { out.m = out.m + 6; }}>x</button>
