<script>
	import { SvelteSet, SvelteMap } from 'svelte/reactivity';

	const set = new Set([1]);
	const map = new Map([[1, 1]]);
	const rset = new SvelteSet([1]);
	const rmap = new SvelteMap([[1, 1]]);
	const proto = (/** @type {any} */ it, /** @type {any} */ native) => Object.getPrototypeOf(it) === Object.getPrototypeOf(native);
</script>

<p>{rset.entries()} {rset.keys()} {rset.values()} {rset[Symbol.iterator]()}</p>
<p>{set.entries()} {set.keys()} {set.values()} {set[Symbol.iterator]()}</p>
<p>{rmap.entries()} {rmap.keys()} {rmap.values()} {rmap[Symbol.iterator]()}</p>
<p>{map.entries()} {map.keys()} {map.values()} {map[Symbol.iterator]()}</p>
<p>{proto(rset.values(), set.values())} {proto(rset.entries(), set.entries())} {proto(rmap.keys(), map.keys())} {proto(rmap[Symbol.iterator](), map.entries())}</p>
