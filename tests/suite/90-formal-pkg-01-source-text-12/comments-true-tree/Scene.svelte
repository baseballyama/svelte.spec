<script>
	import Child from './Child.svelte';
	let { v, t } = $props();
</script><!--note 1--><p><!--note 2-->a <!-- note 3 --> b<!--note 4--></p>x <!--note 5--> y{#if v}<!--note 6--><b></b><!--note 7-->{:else}<!--note 8--> z{/if}<Child><!--note 9-->{v}</Child><svelte:element this={t}><!--note 10-->k</svelte:element>