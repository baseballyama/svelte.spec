<script>
	import Slots from './Slots.svelte';
</script><output><Slots><p>{#snippet row(i, s)}nested {i}{s}{/snippet}{@render row(5, 'n')}</p></Slots><Slots>{#if true}{#snippet head()}in if{/snippet}{@render head()}{/if}</Slots><Slots><Slots>{#snippet head()}inner{/snippet}</Slots></Slots><Slots><p>{#snippet children()}in p{/snippet}</p></Slots></output>