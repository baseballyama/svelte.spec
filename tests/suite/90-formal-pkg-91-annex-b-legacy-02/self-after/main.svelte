<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

{#if e}a{/if}<Child />{#each [e] as x}{x}{/each}<svelte:self />
