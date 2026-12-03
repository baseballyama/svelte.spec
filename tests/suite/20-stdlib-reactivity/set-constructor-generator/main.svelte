<script>
	import { SvelteSet, SvelteMap } from 'svelte/reactivity';

	function* items() {
		yield 1;
		yield 2;
		yield 1;
	}

	function* entries() {
		yield ['a', 1];
		yield ['b', 2];
	}

	const set = new SvelteSet(items());
	const map = new SvelteMap(entries());
</script>

<p>{#each set as item}{item};{/each} {set.size}</p>
<p>{#each map as [k, v]}{k}={v};{/each} {map.size}</p>
