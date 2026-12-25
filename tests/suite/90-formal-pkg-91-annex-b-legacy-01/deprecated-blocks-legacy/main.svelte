<script>
	import Child from './Child.svelte';
	let c = 'p';
	let v;
	function f() {}
	function act() {}
	function trans() {
		return {};
	}
</script>

{#if c}<p on:foo>a</p>{:else}<p on:bar>a</p>{/if}
{#each [c] as d}<svelte:element this={d} on:foo />{/each}
<Child><p on:foo>a</p></Child>
