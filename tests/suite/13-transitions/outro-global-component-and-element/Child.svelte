<script>
	let { t, log } = $props();
</script>

{#if true}
	<p class="child-global" out:t|global onoutrostart={log}></p>
	<p class="child-local" out:t onoutrostart={log}></p>
{/if}
