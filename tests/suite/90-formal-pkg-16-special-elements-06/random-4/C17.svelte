<script>
	let { s } = $props();
</script>

{#if s.v0}
	<p title="n31"></p>
	<p title="n32"></p>
{/if}
{#key s.v4}
	<p title="n33"></p>
	<p title="n34"></p>
{/key}
