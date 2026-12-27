<script>
	let { v } = $props();
</script><svelte:head><!--note 1--><meta name="a" content={v} />{#if v}<!--note 2--><link rel="x" href="y" /><!--note 3-->{:else}<meta name="b" /><!--note 4-->{/if}{#key v}<!--note 5--><base target="z" />{/key}</svelte:head><!--note 6--><p>{v}</p>