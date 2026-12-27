<script>
	let yes = $state(true);
	let nl = $state('\nx');
</script>

<svelte:element this={'textarea'}>a &lt; {nl}</svelte:element><pre>{#if yes}{nl}{/if}</pre><textarea value="
{'x'}"></textarea><p>a{#if yes}b{/if}c{@html 'd'}e</p>
