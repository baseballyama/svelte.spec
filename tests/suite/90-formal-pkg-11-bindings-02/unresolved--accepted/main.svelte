<script>
	import Child from './Child.svelte';
	import { writable } from 'svelte/store';
	const store = writable('a');
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<input bind:value={nothing.x} />
<Child bind:x={window.x} bind:y={nothing[v].z} />
<p bind:this={nothing}></p>
<p bind:this={(undefined)}></p>
<Child bind:this={nothing} />
<input bind:value={$store} />
<input type="radio" value="a" bind:group={$store} />
