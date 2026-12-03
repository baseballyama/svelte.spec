<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("a");
	export function set(v) {
		s = v;
	}
</script>

<box k={s} data-x={s}><ns:leaf k="hi" data-x="hi"></ns:leaf><box k="a">{"hi"}</box>{#each ["a","b"] as v0}{/each}</box><ns:Leaf>x1{"x1"}</ns:Leaf>
