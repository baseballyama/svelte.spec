<script>
	export let visible = true;
	function foo() {}
	function bar() {}
</script>

{#if visible}
	<div out:foo transition:bar>...</div>
{/if}
