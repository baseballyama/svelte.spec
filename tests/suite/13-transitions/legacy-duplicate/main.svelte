<script>
	export let visible = true;
	function foo() {}
	function bar() {}
</script>

{#if visible}
	<div in:foo|local in:bar>...</div>
{/if}
