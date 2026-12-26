<script>
	let { ns = null } = $props();
</script>

<svelte:element this={'svg'} xmlns={ns} />
<svg><svelte:element this={'g'} xmlns={ns} /></svg>
