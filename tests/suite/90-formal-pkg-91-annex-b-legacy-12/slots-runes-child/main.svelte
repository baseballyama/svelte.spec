<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

{#snippet s()}s{/snippet}<Child>content</Child><Child>{#snippet children()}c{/snippet}</Child><Child>{#snippet item()}i{/snippet}{#snippet other()}o{/snippet}</Child><Child>{#snippet item()}i{/snippet}text</Child><Child item={s} other={1} /><Child><b slot="item">b</b></Child><Child let:v>{v}</Child><Child />
