<script>
	import C from './C.svelte';
	let r = $state();
	let on = $state(false);
</script>

<p>{@render r?.f?.('m')}</p>{#if on}<C bind:this={r} />{/if}<button onclick={() => { on = !on }}>on</button>
