<script>
	let on = $state(false);
</script>

<button onclick={() => (on = !on)}>toggle</button>
{#if on}<style>.t { color: red; }</style>{/if}
<p class="t">t</p>
