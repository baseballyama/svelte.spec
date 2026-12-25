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

<Child let:x>{#if c}<p>{#each [c] as d}<button onclick={() => (x = d)}>{x}</button>{/each}</p>{/if}</Child>
