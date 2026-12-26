<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

{#snippet onclick()}a{/snippet}
<button {onclick}>a</button>
