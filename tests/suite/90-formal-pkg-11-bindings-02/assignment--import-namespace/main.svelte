<script>
	import Child from './Child.svelte';
	import * as all from 'svelte';
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<Child bind:x={all} />
