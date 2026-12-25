<script>
	import Child from './Child.svelte';
	let { a, b } = {};
	let xs = [];
	function f() {
		return {};
	}
	const g = f;
	const h = f;
</script>

{#each xs as x (x)}<b>{x}</b>{:else}<p animate:f></p><p animate:g={a}></p>{/each}
