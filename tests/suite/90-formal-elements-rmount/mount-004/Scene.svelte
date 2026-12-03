<svelte:options customRenderer="./renderer.js" />

<script>
	let s = $state("hi");
	export function set(v) {
		s = v;
	}
</script>

{#if true}x1{:else}{#each ["a","hi"] as v0}{"b"+s}{/each}x1{"b"+s}{/if}{#if true}<box data-x="a"><ns:Leaf>{"a"+s}</ns:Leaf>hi{s}<ns:Leaf></ns:Leaf></box>{:else}{#each [] as v0}{"a"+s}{/each}<a-B>{"x1"+s}<myEl Title="hi" id="hi">b</myEl>{#each [] as v0}a{/each}</a-B>{/if}{s}
