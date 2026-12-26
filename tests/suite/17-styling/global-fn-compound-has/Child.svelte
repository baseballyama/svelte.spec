<script>
	let { children } = $props();
</script>

<div class="x">{#if children}{@render children()}{:else}<p>child</p>{/if}</div>
